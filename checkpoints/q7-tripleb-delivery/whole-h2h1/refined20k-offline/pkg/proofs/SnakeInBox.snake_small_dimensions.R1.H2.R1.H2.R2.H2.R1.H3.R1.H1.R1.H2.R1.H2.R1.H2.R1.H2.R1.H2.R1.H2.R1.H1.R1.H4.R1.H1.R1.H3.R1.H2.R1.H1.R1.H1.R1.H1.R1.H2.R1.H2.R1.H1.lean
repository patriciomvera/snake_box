import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61dc39863) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ba354668c5)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61bc3582b) (leaf 0x130830))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043f879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3346288d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3bc73867)) (.fork (leaf 0xea1942a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbc5712e0)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2fc588af) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e27c4780f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12581a)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d63346588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb355f2bc)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd2d9e33a)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1101e9)) (.fork (leaf 0x1021e42c839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa25449815) (leaf 0x143856))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe05b924c)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe618c29833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac678cb)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b45588b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x10e1ed)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xcf597242)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5d03a)) (.fork (leaf 0x1161a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb2362)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1a433847) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11b806)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1da1b43284d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd65a5348)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c64851)) (.fork (leaf 0xf61b43584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12222408809)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021f43d83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758730c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe35bf24e)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0xda19431825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644a889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1a233c668cb)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21a433865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11d80a)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10c147) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc34867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb5563234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21b43284d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19626c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2246)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3686b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x115195) (leaf 0x145683286))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12789e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb155b2b4)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x19224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd159b244)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a433829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x73066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e43b869) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021c43786d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdedb624c)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 13 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce19c23827) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc7e881)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb956b236)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce12423843) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd85a9248)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x120890)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61d439833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe45c124e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1de39c678c7)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10413f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d62bc568ab) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043c871) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3346284d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de39c63867)) (.fork (leaf 0x1ea1d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc4782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4748d1)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdb5af24a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x10ea1b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d639c71863)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb4561234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19623445883) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123896)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc4d82302)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe0dba24c)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1a432845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31833) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc738e3)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda19416825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x122894)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x6a054)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1141d9)) (.fork (leaf 0x10716f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10415f) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4c821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xea1cc32835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb8569236)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124898)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x15222414809)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc8589310)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c457831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144858))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe3dc024e)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d236464889)) (.fork (leaf 0xca18c22825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39853) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1da3ac668cb)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba35462895)) (.fork (leaf 0xf61ac2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0xd219c32849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x5602c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdc5b1360)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb6565234)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4246)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x104a07) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1d439863) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e434859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x110619430))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdf5b736c)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc78881)) (.fork (leaf 0x14e29451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba56d236)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd95ab248)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xda1341680d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3785f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xca58d240)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61dc39833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128820)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61dc39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1be35c678c7)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043e879) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba15429845) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1de1bc35867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x20238440861)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12589a)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11a804)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1b43582d) (leaf 0x106605408))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123816)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3b47586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c436851) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144681286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe05b9370)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1a432825) (leaf 0x129822))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61cc31853) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de3ac738e3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ac2582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x10f1ed)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x122814)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x6704e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xdd5b324a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3346584d)) (.fork (leaf 0xee1bc33863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c718a7)) (.fork (leaf 0xea1cc32855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb7d68236)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b42682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x124818)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c234467851)) (.fork (leaf 0xf61b43582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61d439853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822c457891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe35bf37c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d234464889)) (.fork (leaf 0xea19431845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61cc29833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ba36c668cb)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcdd94242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c658c7)) (.fork (leaf 0xf21a433865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x4f01e)) (.fork (leaf 0x15a29451825) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11d88a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3d479873)) (.fork (leaf 0x16224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb5d64234)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21b42682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2c45688d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3ac678af)) (.fork (leaf 0x1962ac45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x10317b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc658523e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc3a873) (leaf 0x13583a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x145683504))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb1d5c2b6)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd1d9c244)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x79072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e43b839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021c437869) (leaf 0x110619268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdf5b724c)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc7c881)) (.fork (leaf 0x1101a1) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c71867)) (.fork (leaf 0xf21d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb9d6c236)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd8daa248)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3182b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x108153) (leaf 0xc9d8c240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61dc39853) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148689510))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe45c1380)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0xd219431845) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee39c6b8c7)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10813f) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbdd742e6)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x107147) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c45782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4748b1)) (.fork (leaf 0x10d18f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdbdb024a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb4d62234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0x107607262))) (.fork (.fork (leaf 0xca13422843) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd45a1246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc53827) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11f80e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12781e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19e3346588b)) (.fork (leaf 0xea1a432825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61cc29833) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x131832))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a433849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x6d05a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43b875) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3746d89b)) (.fork (leaf 0x108a0f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e638c59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10815f) (leaf 0x12689c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb8d6a236)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x19222424809)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x120810)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1e22c457891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1b434865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61ec39833) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1be36c678cb)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xced96242)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c6384f)) (.fork (leaf 0xd219c32829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5b036)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1a433847) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb6d66234)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1942682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20230440841)) (.fork (leaf 0x1da2b45282d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a453889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3282d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc5582b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd259d338)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a432849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1021e434839) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdfdb824c)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3446684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12c828))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc60881)) (.fork (leaf 0x16629c51883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbbd702de)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x133836))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2c45788f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4768e9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd9dac248)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xcad8e240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x110197) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1288a0)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x135676282791d8d134e25f8a5889871ca4393824089271a144c042c38586122e3fd8a5888f729343598aef0d6111c64fd8a0514cd11ae2108ab50845116e52d81e308b5119e0ad84c1037d1186528868d0f110db61b68a5488b714d429044598f621e1222aca5306922adc1a24453903a25e21a4c34914a5113e13c85628873147452d443785ca0b841154435884a113412443bb85d20eea213c2590e2e1924321441382b610ea207ca5b0e2e10264f689da87c3096432486890c850f7e4578b0711590f7650488a887b7249c494824087b3282452d43d78aa214621eac8f911fe299a1e5c8b707950f4e47888eb14cd0db61b6889b079722ec12643bb85ce08aa1d5c551013208c21d0c6611252190a1c6c6e115d61b6a1c5c107021209221bfc9f713da14821b8c23b153e08da1b6ca55112e07ec44d433f86ee0dd4115433d87a2238c52b433b869e0d5412443399dce3bda149c2931a790cd61498d3a86630a4c69c432d852634da194c2931a690c9661f8c4a863f30fc6244305987e311a181cc3f18890c0661f8c4285070a0c61e42ff850630ea17bc28318710bd61418c3685e70a0c61a4285850a307a175c28518390b7e1428c1a85bb0a1460c42db850a305a16cc2b517790b5e15a8bba85ab0ad45dc42d3856a2eda168c18f17350a5e14b8b8a859f0a5c5c4429985322df215cc29916f50a2e5b682b905162d7a166c2b916b50b2e52187da8593291c2fe42c3948a0b0a162c8f314ad0a6e372864d0d710a566a887fb1aa50a4e69880011a650a3602b8a52851324ac4968240832b065435d4287862600c418d42859826096460a4283986230cc0aec66902ba29620c9cc21152e308a070c0e117d1002e0058bf917d20a0c005828f056a2fe40c98bad177a2f3c0058bfb17ae2f82141cbc1151e2f0a0c9cbe917462a2c5d2400b858a064c15a8bbf051e2ec414d8ba1052e2e44143828505120a34149828300163bd47798b208017002c597428385062cf2149c293168d0a361468b5485130a245b24285850a2dd2143c2951705064e15a828f031e0a5c14c8bd317aa2f045e18bbd175a2ebc5d18b9d17162df4164828b050e2d745af8b59169a064c5a542c996da2d9c07442c597ae2f9215cc2b91692093c5a542b9850e2d3215acbb304b62ed2147c18f05362e7a0c7c2b505720a3c145828716de2dc45b48b5d16be2d645a6818f16950ae614c8b7e856b0a5c5c6429b85360a6414a8b8085370a5c5c7429996ee000c5bc4297970a09545c34295850a0a3c5b9428585120a145b14289851a0a245a9428d85260a345a2429385260a547798ef1163d0a560058b2c85270a0c59d428f850a0a2c5b0428585120a145a84289851a0a245a1428d851a0a3c7788eef16390a3e0058b2a851b0a0c59c428b850a0a1c5a7428585120a145a0428985120a2c7778eed16350a2e0058b2885130a0c59b4287850a2cfc14382891dd63ba458b428980162c92143c28316650a1614282871dda3bac58c428780162c9a142cb3505072914598400b94822c8a004c00915aa002a140c00915a6002a13cc00915a2002a139c009159e002a12ec0091586002a003c009155e002a002c00514ee001a12dc00514e6001a001c00514e2001a000c00114de000a12cc00114da000a12ac00114d6000a127c00114d2000a126ca471486298a124ca4514822982120ca43148e297a115ca41148a2972114ca330015089e518800a844b28a40054221943e002a10eca1d0015086e4df800a840f24640054205922e002a101c80d000d0806405800683ff201c00341fb900a001a0fbc803000d07d6400800683df1ffc00341d78ffa001a0eac7cd0005072e3e5800283931f2400141c38f8e000a0e0c7c5000506f63de800a837719d400341b38cd6001a0d8c63f000506be3048006835b181c00341ab8c02001a0d3c5d9000506862d480028327168c001418f8b42000a0b8c0070b3e00120b7c0070b3200120b6c0070b2a00120b5c0030b2600020b4c0030b2200020b3c0030b1e00020b2c0030b1a00020b1c0030b1600020b0c0030b1200020afc0090b0e002a0a9c57d001105462ba8008829f15bc004414d8ac200220a5c55f001105262ae800882871564004414189ce002209fc4e5001104de2718008826b1384004413389be0022097c4db001104b626c800882570f84004412987be0022093c3dd001104961ed800882270b7400240f785b6001207ac2d90009039e16b800481cb0b5400240e385a60012059c2d1000902c61678004815f0b3400240ad85960012055c29b000102a614c8000814f0a5c00040a5852a0002051c293000102861478008813f04ac000409d82520002043c127000101ee092800080f302cc00240778162001203ac0af000901ce056800480df02ac002406d81520012035c0a7000901a6052800480cf028c002406581420012031c07b0001018603c800080bf01dc000405d80ea000202dc06f000901560368004807701ac002403180d20012017c067000900b603280048057018c002402980c20012013c031000100960178000804700b400040218056000200fc029000100760028021000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1f214ec001054e0fa414e44e994122964507841280130024274429b853629321d0c2e314a5067612c83a0833729340cd8a930339152e2a5810089e324a427846a38f0a294205ac25b016914862908a5a8a33146452d45238a46296a21dc43b14b11a7635d8a4c874b0e9452a469580021f3a348c27313911a3e4a58a588d13254c52c4683929a296213cc27914450016002880e8cfb252452c457392a22962140c2810ae5035e06b8a488cf71e1c52846798f062942307c25b0c1d19de44e8a548ceb226452a42c981360b22339c001053919c644d8a548cdf239c52b466d91be295a335c25902610e8e1d18a54874f0e9c52a43a9875229521d6c3ad14a90f8e12e83e28cd3095403e40d181a2292206dc0db1491034e0698a4881ab035452440d981b22922321c24f006510f621e8a58888b111452c444388862962220c44114b101c60018070832f065c526419f833e2932148c2590c85001e00382908ccf237452b43438686294a332c6b71499198e35c8a4c8cbf1acc526465d850228ba1a5c34b14a50d061a08a528cb3002451b465593b2296a328c78914a1193e4f08a5a8c8f277452d464193b6296a28dc51b14b518fe12a85da8c7b1e14528457f8f02294216fc0090afd0b56526868513161ada14cc2df0532301c5ff8bfd1492043a14cc2d514922f5c5ed82990c772f0405d8bc28aeb37d42ba8df68c7329443c18af50f0d06660cc8a4c85db0bb4177822a87bb0afc15e83dd14b118de52b88dd1616163231acc810dda320a273c49d0962268c273463387e208aa233c05b0056119a0d9c38d03661ba41264631918e2334533462f80aa0922316c9a30c5725f458689748b9f173c5b544d989b23aea314c4d91d710b5616a8bf28b87170c5cb45bb8b762e9a313c99512f918961218249055a0d9c18d461b9d2a3a5c30d84cf14b1188e1078a990425186e74a89a51d2d18366d283571b4d182e6fa88bd1bed182616b89030c0f18a407d46058626038c18a4603800a0922300cd1705ae34522fecce5199233022fdca4901a62a3406845f991e623bc17183128bef1ec43c045f58c321e022f8c7930f0517be41888dc8993132452945ed82b6110a2f5c31b0bd329ec18b45e7847208c422180690b3117964f589e714cd17664f689f114aa0ac420e45d794ae0f4c2c645d58562150420e45d3917222d453343d787ae296a2e8c2ad089a10822d6c5e5087f292406d8a7b01ad0ede158853308390d8e11f8238868f131c0bb8494864b1a24348824085af1ed452842d1828e15f215ac3b7117a2952147c34714a50a1635086a304810a0e1f6849d0839064e21f8a58831f093c2d640e18d3a1a5412040df9b4a0d8c6d340bd91ba295a005c1930ba20c941418297185e0a1416b82d10016063c14782b5181e2ff46088bc117ae037c5e08bfd172602f452440df97362ebc0708bc117fa2e8c06f40e1977a2eac5dd8bd117c203845fa42d185a22f2c5eb8bde85af2f5c16b8be117ee002c60845d18b8231620c9cc6d18d6174462d819318b9174614b8c2b05fe0c7c175c5c118ad0a5e17585d105aa2fdc14b82d717c5174660682d517e22fa46058bff15222ff216ac29717ae2f7a14cc28b178d0a5e14582d117990a2e16a85d10ba60a5c14c85cf0515174e2e18b988ba316ec5d445cf96ce01645b445cd9a46001c69245cb9abe00146b045c994ae35b44188d6e8b8f295c71389031c4914de74584b11d19136626c8eb70a6e3ad226cc4d914b5171676b82811db10b6676f80091dc10b5e1688bd105b216ec1478bac85a30b5c2e285c305a117162dd8baa8b872e4c5248091172917066268a510d4a313a14aca531aa6354414a82c114b116fe121820f0b7b0224524426399aa098c66b45bb9746026c5d245b9931225da1b9c89d14a906ce36b81b30db50da61b98369049116de4ec8a5a8b6b01e4039820c8b5f25dc57b897e8a3f147c52d45ab94a60cec124804d08a916a652d8a09123e27622d3c6b5149916963478a5086cf08fc122824906ca0d9c53245a383be078411545a186360a1c21280f70491167e3cd826b1499167624c84a114c90d9e24c83670635166e24f83ef08391666226824888071014201822a8b2f294c1a3834b1501165643c887b0499164e19d83148b23225c52a458f8a660fb4292458d91c6295a2c5c2370b13090c12445878f3629241e1808f01a5161613787828b07232c468824c8b03239c52b457d841a2a14108405980b2294a2bdc7030e02299a2bcc819048115de52b881911bd136675a8eb709b227bc52a4575918a23041264571903624ac4bb456f924624841204345868a294a2b6cc871939091e66a824719ad15ae3ea889c8ad322c456f88aa8ac7227c52a445b87da116a276c3e709d915863fd894c8abf19844a4455d9d3e09cc750455b84f6040a2acc24d0fae227a2abc90107bd152e54480fc8a771a144bd451d9b8e3772288ce3104ba38ca27ccec109f1141e560852089af0fb428d42c789ae0b1a282ca53098e0d1226ac4d51d9513e626a8ec889e319fc330842689df0f9c27044ed8a66148a275c94f14b113a650187b7146d139e346897c89cb294c25f834689c7294c263834689c3296c2a8845a89bb09cc26e44df9cd6114473644dd892e112425a84e889b7293435f86c90d69136675a85431d6d) (ReplayFast.packedGroup 6 0x1f4c34a4803811e1f8a400ce5f1ce11ffe31a8c8a85172f5c14547fd8672011415c47f99b5e1fde6c18d98805b035c01680d2838f32040e38c828fe329640c98ab708851fbe7268e5e8fdb262c25887dd14991fa6175831e8f83135431487c08fcb320437c8c828fc7051410547e18a6a14922c1cdf50b0637da3eec14508451f6e4c58976835f158c0d785908fb3025c05a47d799021bc464147d19412155452c47bf88961efa0d6c8b1035a22a2322c38b01a90486322829082372ffc5fe811b024209223e7c29104811f366f68e0080ff01fc33447cb9a7e0acc6a042bf857e19ca3e4c12f14c91f1e16a8ae70b4d1f167288e631ce91f0e15a82488f830bac27c831e8f7f112453244bb897629623dec98b0d0a268c4bc47bb9966332225dc4490976110a2acc98b12f10db652a836d0796178c2ac47b98a72146a3dac14114c91ebe252804306251eb611a8a9b046d063e1208697031d1eae3c986810f191ea634d857e8cf715fc578867a8f47293425281450f4605ec0cc47a3949a12940a282a70f42066234bc6970d2609023d0c17904551e7e345868704811e2e2d8818e8f130fac1f4822a880324bc52d8401124a29623c3c31515660c623c2c7930d1a1e323c1c22b0b4604c20cdca4d038a01040cd45438a72150c320463387de18ca13ec27504fa29923c0c7a70f221a8a276c4ed14b51df60f681eb04551dde52482690106034a3bac2d70afd1dae0aa866a87ff0ffc1fe822a8ed3293425781450ecf065c55081988ecb07141244763811e0e923b0c2b1095e0c4a3afca4d04d204e40cc475d807205fc321475b8c2218fa3acc08f14a91d5e52b8755905e199a1e2c8f3078a29523a9c8f311de2924252804306291d4652a88ef0b211d3e52886810f2619423a6ca4901b62a1c06a474b82b210ea3a4c08b01ad170e73785c28e8f392c73047459c963972198ce411c3a0cc23a1cdf91c151cfe6e88dea8e7b37446f246cd9b5636fa364c2951b291b166bf8d948b9b35fc6cd45c98b9a172235fccdb19e11aee66d8cf68b83170466246b9995e331235bccaf199515762ae8c9c8d6b321c65142db85b631e2359cc6118f11ac616d8c728d5b318463945cb8b961b346fd45cb86521b246f3432986521b146e9432985ee1afc6e042f785a61aec6d642d3852a172c6cb4295852a0b4c17b83291a8d0a5614a8d8085a717fc16986b91a1117fe2f886b719e517c62e286b519b917162e086b3198d17062e086b1196117062ae86ad193d157618085c119110c0616d830118e90b6e17982db18c506065288177030217c45264033801e00341278053086e00ca29bca2712c10b3651385fe85170a2c5f682cd0b8a3012179c28b05e615745f744d98a6e136236ac6d509b11b6e29b86da8e6f1b5436d47339cd239ea398ce671cf51cbe7348e788e4b399c73c47239c8e395a390ce471ca91c7e70a85ba8e3b37cc703471b9be2381a386cdf31c091c2e6f88e048e13371c6ef47079b4236da381cda31b711c061968d8a852733f414946ff99fe0a4a37eccd119cd1bde6698ce88de7329c65d46ef995232f2005c00b19291b8e0058c9285171b8c1458bc88dc72f145ee42d99d9e0b6218fcecd05b10bfe7678ed285d73b347694297852e31f2167c29718f5002e14b800b18fd0a661678c64852f1b8c175831f05fe0a6414b8c2c8dc70b3c63446e1859e319a16cced105b1135676184d489b33acc26c46db9d621362314ceaf0c511b6675686288a6f3a2429b46d59d0e14da2e7ce850b9d1b3e74185ce8b873a042e145c79cfe170a2ddce230b750cd671083348a23387c28885c71c5514462888e368d9b378c364cdcf0d8b36f435fcda90d77364c2e5c2951af90cb66a6832c860b352c18243039a920c0a2e4cd4505ed0a5619485c90b96350c14a8d548b97172c6b145c98b9235c2149cd1105250bd668782f48c03343417a42dd9a160b722e6cd0705a50ca635c83290b9a34143008d188b9b173469346b999de1ade66c86b599861ace65686b199361ab664285c198e20c0616d8c5e85e7300c16642db8b8a170418082f3184a300416d45c18b8231422e2cbeb0abb2f145ec42b996b20ae219ccb5705710b6619c82d90b8a3b7216cc2d91dc90ce619c855d0b8a3b6a2aec2d91dc514de2ae8e9d0a6e3a4a2aec55d1d4d173e2e78e9b0a6e3a422e7c55d1d49170e2e18e990a6e3a3a2e1c55d1d4516ee2dd85c71c5d16ee2888e3a866b0cd42e38e2c866b144471c43318662171c71443318a2238d2196c32d06620a546ae43318b9635aa196c5c91af10c16182832d052a356a196c5cb1ad10c162e48d7686070c0c18282951ab10c162e58d66860717246ba42f785ee0c0c14a8d568607172c6b242f78b9235ca149c29305ee180469042f78b9a34ba17ac33505ea180468f42f58b9a34b216ec33105ba180468e42dd8b9a34aa169c32d05a6180468d42d38b9a34a2167c2cf060a0a6461482f6859f170462a42cd859a0c0c17a82dd184d0b362e08c5285730b4c2dd85c3059e0ae416685ce8d57011452443d19c3638641e88e19078a386a1e8c2c514a90d9e1e88a528313090c1b34187830e06242c945e18a6a15144ee413184b205f40aa81308bb709542f085da80fb0954041807c8beb29443d885f48d5309641f5813b02611a9612a80b70132))) (q (q (ReplayFast.packedGroup 6 0xcec2cb834501620924026425d88ba0974532492594a2278c33d89e50f661e94211895714cd24763c9879f0cf1246638989ed13c5245e01f83168e97010c0cc459394ae20b40948a5711c6295433683c511de292424e8a5305c6244c46581c385c6164a094ca5704b2294427a861f0c3a09040e183db025201ec41688f30fe61a52094c4f514ae238c52a8a510c3e18740e183db0a1e1424310874b14a615942b38a49027a15f433584730846044c124838b009a044c124814d149200fc19d884b00e204a43da48f385660a0a3dac0a10f691d2e528871313da22920e1c1c314ae238c2b2856709ea142427f850f093a29645288a490c4229544798091122e1c4c4f6815914a2188448b813d14a2187c12c861d0482295420e866b056605e4526874f05ae22f4118874b123123ce52c8a511492188452a813d08461074089859905660e2c45e88f306e5246e52888d5120619443408a4c9233158c04d88d7115d245e52c8a49027a108c105811302921664224826507162994094803f109523ce1e2847f807e212a215c3c50b21070e52888e30aca159c27a85090a1e120423f8469038610ac52b8a490122187c12c861d04820f6c47988bd14a923ce2b58915078a23642d082b30fe61a52215ca59027a10aa0e1ca5111e6070a48ac677056604f420e456b94aa23bc2b547c9827a082a215c66b0856108a106c0030499070e52b82591492188452a88bd04920e2c01f843f01b204a41068a57078a187c30e824114aa1c4c4f685630386070445286b10b562962106c265027a0834211814d0f91244e07280f50bd5243e15885a0921b1fcc34a48e3893a142428788e292171e4c09e88d4920f188445b88fa91ef1fcc47b423584722a2411a4905809a1822481c13911fb09a410547af87861eba3fac13d08391d2e3f987f50e96296247dca49007e0f0c06c48f78fea10ea479c0e502261092476c3c31131238e4718087076d238e471813d0cd5237e52b86670eae237a473ca510e261e4c31c48e593462372471c07b076d238641788df905a130a46ec81d09252356137820a88f7011423d48d38f36034401f8a48826f04ac09b8a64919f2944466c68108b1231e02688c6919700fc12448c98c4222dc06d48c781620922462ca53051e0d2c54048b3941222ca460ca0913c522de0848a489167296443b48a781fa019c07c48a59412278a44fc0ff0a96025c0268598913b296c3e8864688af0e2c22b88949137034c03680d483bb320464181dd04912266158849d0625225e155831a912b042c0868a649127044c12447ab8f621eaa26bca5b0a66135a41bc49d0ba920ae72d87250e6e13547318e750d9e1b6427c882a8c97192c29a828285830b0452942f385e6043a3fec5350dc91c7e29c83a48dab152c42586b1878a0d9c33744598c3211622aec61b18de29243fe8bd70d6215b4412855c86730ce436a43d187a21c7a198c83707a20cc22e1c3390b85171e19c85c68a230f4428846e18c361b822e4c7cb0b910a5630d87cb05720a546cd43038f960c0a2f8c61b057217c467b43058f960c12380c7cb0e010b3e30d82ce8533186c14c42db8572186c16d42978c360a5a194c2b90f96186c1948de485a7186c3e582b905a51b2615c861b0f961b222e0c61b057217022e2c61b0572171217bc2b90c361f2c17b8dbe911f0ae430d86b08bff186c15c85fe911b0ae430d85f119e1222630d82b90ab90c0630d82b906010bce30d82b905e50a2e30d82b905151bce00586f28ddf002c377473786721cda26cc33909b11b6e19c86da8b9f0ce42e746cf86721b3a391c8370e451c8641b8720866b0f4419a45bb87a2385c2dd4883906e390a440c8371c8921ee53287bf092e108a43cca49021200f406d487782b219aa017c199005e067a2fbc5f714a121d61248599055a107a439ca5910e3056c11c486f94aa09043ea85908ee3091c671476f8ee21dbc126486d80a608aa3c6c7b10d321e3206bc0d914f2035a435c675160219c2434c0e504911da6526804304d21da2433c0390f0d219666a826119ad218e16088b090c30d5401f831890bf268c52c485d94aa023c2a083a290b70ae430d83010c6a15b242cc31510af0d441a98a6490ab294c12185ab10a70cec15d834a90a3023c0488590909f207c426c8ef0cd9212e52480d5150a0362109c0890486084a421c1451085200e2a088029087010c25781a2907f294c3068db2907720dc1e88e491b22294c6c28d991b6a37146ec8ded1c02384419a8e451ca220ec7268e430a2238346fe8de91baa370c41ec60d1b5d20ee19c8e65100a1ccc36d86cf1053135436c84f910551b8e0478a488017186c371883b18de20e4414800a90770b3c0054839838e316a41bce3d080238fa30dcc21028e308a19cc61b14a50ae615c86ab067120ae76a82d890530a6414b4827897e1252412c63518b9208e25f843a806f293401b849f102f05140cc4049809200d432144d189a213044bc410f97fe043c5fe41f783ee15ca309c6130c2e09023e3ca4d0dd21a143e3481580a620520fdc1fb03ae22c240ac0370c85124e4c5849290270aa4408c2bd0ce5203e08983bd049107de0fb867c901b149c292480b86ba0922372c5510a49193652686e50c9a0a6c56b869c9013125c53248078dca0932402ce751cee137c72c8e5e8fa7) (ReplayFast.packedGroup 6 0x296443b45e794ae275c2f385db0c3e062426188190d2a294c0fe87f302b229622f3c8ef0eb20e9a2edca570aee19b440f84c286c705643f841d594b2130422141cb8c3e1874120411593ae274c4e7809104b2295c52885650ace13d428484ff0a1e143408a8a5714a2072c30e88e68397295c528836f0f26096412083db039629640ea874f06c60b5c0ac88d708ae08c20eac6790b4a21da08ac57d0d0217d408a8a5714a2187431b86391216023c4a48a5510d6228c31f41158bb6188430f818907b6090452c81d50b26082c48d83a704ca0b5c0ac85810cd60d9c1228473090221ec21185e714a6045444f45db84b2295c52886391216023c4a48a5511de213c4374593811e134e4a48750891b03e454680fa88af026c45443a7878a23bc1d4436f94a2187c33e436394ae29443c988cf04b218e43a786210c3e0b5c12083db03aa29642c0887706ce11cc211844908ae227c529413f827a04fc284850f06c6056448f8a5886c71244335426b867a0d22113c09b0c7d04fe27f8a5714a2096409f861f0c3a090428484f50312294c2878227105a1a5212eca5301ce052c19d838b049216ac026803f079a1ed403840a181422992113c1fd0fe601ec04f8a5910ed08760ac88770fe210ec23980b30676245c12441fd91ee1fcc2694189827a23ca0a6c49d05c60cec2f485a0827f292409e818903fa04fc0a6809104e6295c52885650ace13d428484ff0a1e14341b1809f091a12042d288e70afa08744ea84c304b908764f1867b0cf2089c3d2826b11aa0acc047894910a219d410e862486c72944335887702ba0d8c52c4273949a05e4134874a84bb23dc12e8128831304fc0a6809114a215942b384f50a12143c286813d1276239c2be8273031219ac43b815d14b20d8e45988a50d061fcc2614189813e11cc246818914f60c5c19d8a5284e7295c528820711de15dc26189e3116611cc20e420794aa0eb454383a6831319ac239831b050e06220feca570c6e16341e2849d055a092401f836e827f295c0488a510aca159c27a850909fe143c28689d11396164c4f6813d0afa1e6c10383670c6e199c2c68831078a24ec24e82ad0cf6108c16b814b049200fc18a81fd027e0dac04f8a6506c5081e09e875f14ae29442c982b3040e27b409e808f11aa18e2103c9ed027a15f44f289e90cf618e43d987a512162524122823f040e295c418848d0cda19ac43b83d302ba176c52c42078c4a16341b98a53040e299c139889514ca1a241e083e28ebf29340bc849f04d2108c017875e8f3713d409e82828ebf039c124468981c60d7c1244625847e09141e288ef07a609cc24e8a650c4a0dac49a45db933a15ca0a6c14d13961424287813d092207f22c9ca550786023c1d441fd8cd621dc0ae8a590d0615cc52987fb09920b8c19d8596829b2944284850f029a1c4c33e85db149905360b2816114a213fc28784f50a1207f4284850f13aa04f40a641fd8bb629343cf86790d12164c528867b05ae01ec0fe82388b2712442c946898b3e04f4105467d82ca058448e8a5084d7292452a86e304d5176e0bc81390b2722cc4f1450580ae14122b0c3c50cd909ae1e182b1075d09761b38854829b294c171849104d504a652c868915d61a0a048ca510ace13d4284850f11c604a42c9809104ba275c38989d513a2130c5248a5714aa213c52982e3067604f42be814d047e176c23984690b3a19ac43b812502ba29642b0834a8bb7295452982e30676295c4898249007e0c5c0e182b3078a22f42b1426b94a619ac43b815d14b215cc341833b136a1fec2cb425d949204f42c9812914ae238c52a825914a213d428484ff0a1e097431b884f048219f433d82d704d61d7c04f85a50cf2239c11885db11a909ae12480e50226107a12ec13d0252295c27a850f04ba09ac3cd83c50b1a0d9c1248a5314a219ec31c88e70f62235406080c90bb91e6e1358249007e12740e18a528bb7026c2ed475f94a619ac473857d043e0424482467d949a05e413488688bbb01342a5436f8386294a135c4f5027a0394141425d949a05e402184a50ebd04de19d83168123238c09485930122275c287850909ea273c09e8a5714aa294409b825d08e612342d2867911ce1e6c1058949117a19c433a886b078a0acc2d0425d826e294443b8a59093a295420e842301ca0acc4ae895b0492000c12688d10cea178c4a485dd1492082c3cf8584826f29340bc813704d618e209bc74b1491024649d83a10252295c4718a550aca159c27a850f125e01ec04883c511de2924473857d126e053407a812b04920dbc532823e8123143c2848129125e01ec04f887702ba13d42c6836714a602444ea833b0cfa24ca048ca510252238c529858d06ce143c284892f00f6027c43b8a590aca159c27a88e70c721e6c1058211029a08fc0488469026e231c2cb40919492024452a894b14a218e43cc89cb124a0974211494b917a19c24a4c091149121a6526849f005e21a420e474b949a12943a5493b949a05e45248043094a1d7a49bc49d126b1e1c01f86249267013412480e5050519f652c8345069213243fd867c918f231c1a2492f827a24bc52b81290a12143c09e866b11ce11cc4718a550aca159c27a83c511de29242be8913029a08fc124803f062a04ac1b78a64925f04a4529858d06ce1424287866b0902)) (q (ReplayFast.packedGroup 6 0x24b4393886f087611141a0815d089a01344de442794ae20741ba8a550bce1d6c000850311de29440e5892d0e2e24644fd87130cde13dc21389870e320f52213c92d014a029c055898112ee133c21d815d084e0a4452681470b351c663c787a50ca11c5e4c189991301182638b87190481113e52b857f11ce0b5c5268043095e0c5c1898353069e0d541a8833b078a0f241c580970b1a0cf411b860900f2092c19582df14ca1efc2278251049116566d285951b4d272e52984cd00ae0d023e0c4d90f8121be25f84cf103a21bc4bc8a4d0962051420e49c99492041c4894273879209ca4e3ca57103a179a4e2c0a501560514257841c9387187414249bb937629624e0ca570c2e21624dfc4cf08da25f24dec2910b120b424ddc4cd08252206681826f1a010a5e4408297137231da14bc297191d26e66408c83154a31ba4dbce6b041a39b21fdc1df07f621da4dac08f04d2082c4d9caa70411132626484bf0ae50e9e47783c5074e03941d24815893a0a9c189441394b2154420947b994b60cfc3dc461582f62052308ca490786010c2fd445b88b6296a1ffc6110c2a09020c9c013001e29641ff855102b2064a4d8c2490b1202344d6c06d11c6245405a49ab92fe2bcc4ba49a7991618d44d049a59bda398c700893b0439268662e86b3149a322c64681c718de1ab24ceca55058a19c24cdc7d50d29265e3058dfc932b0f2c12687eb1161264673885ce90b3295c48086668def1bdc6668cc08e47184430a82888e43167442c45bb8b761c8a181c5bb0e410b7616e8302859f0b3c6474881852e3242391c8810e4514464408e52865b14446fc8e0e860b0c143e5832d1b1926361828d8891070c146c345118a22220a19ace13066906563558194899f133c4d18a58899f133c529426f84de2922434c86914ad1c5638a868d0f2619e2408c015102121560b28161105e21523cdc01d0f3522765248109013e0362249c9a3123e124a3b1ca550a821d8a439c5511139213e50487d110e5210e1348842902b02e440a4813909e295a1f4c3e910251d6e34c8a508bbf1c442ef875a8f031e04528475d85d21d722f6ca590aa217b23acc3fd0eb121ae4358a548cf719ec528497b8e1e1924343829085970acc16547ff8ffe1ace37086b28e931d245244973812e03fa4b8c259045525ae417882d048125a6504864e92c320bc144495393da191a4a8c7130c81253e52d84030a352536201867292970514526493b9c220cd2207ca5b125a103a0e4c241039222c2259c4b3050124de524803901b124d652d882f12670a2432a481187fe204232ec91f14b5194e4fa865c8243194c090492f883e10940a384b10cbd0fce1f983f504552496355865e817702ec52448c181fe29fc08043d187a21c82279c4f3149a0514460491d860222242b681c718dd0ef61de860b14a9246e480858c922f03fc5408102922b0194034820e92272924044843e921737f4482c8831c1a144247bc01d003218f416b858b012d16f600e80190b12083c0448a488b3f01cc2cf40678b7a167c03348a5803a00642c480970f59019e03388a491c701cc03c820e80db01b403a820e900f1ba440341cf839e001a279ca510d1a142c27984fb0b7a019c2cf88a5803a00642c480b5012d167e528807900d6167a033ca5100ea019c2cfc20f0b3e2292467c01d003216243cd479781361e5a1decdf5077a37da463c01d02362922460c4f30a16007400c85890afa29223a1c743066122ce4168284914b18f416b82368af3207c2bc489f8c3e18742b7487b8d42248c4ba486f899e12fc4c5868508a521a6120882d0ccd035e06b8a4890ab268c070897490a31efc08c811f0b31213607a82488423082c0378210901337d44078df68ff7332466f47d994922f5c17947c58d9e22043e247b5851220b434a479b87161f623ccc5670aca215a3cbc0b504851dbe21d80b308851d7e75f85531d791d661ba82a505c220423a8c49d055a0ba4344c03906251a0e5288241098618742bf45ef94ae18642f7467d89362022318c0cb019a18141c5462194ae23bc4278577048117be52b89010c6d17a61b386368bcf213452b448b84de116622c8a5088bb33543b78cd685830b0424543e3862e2ac418a436b87b62302113c8bd089d04fe52488ef0eb1045624e81c2806300c402a80d0814307640ed8a64813f02dc05c822a812304f4286850f09fe142427a85670aca294452b8091027e292411381150c3a187c1b5849d0506108c1db82ad08a211742318a5504920e2c52c803f07b6294c04f833b009a070c4f68071078202842be420d88a2119452c824912b608321b5c49d0e26294c09e82e30676108c2be893508ba118c11f827387822992113ca57093a294411387130bce04f414184230afa0ab422e8463047e0924532803f07820dac08f83e3062a0d9c2f7422794ae1274528813d0506108c1db82ad08a229541248a590006256c4ab895d12b2093431c822711aa252454281fd0cf61e643c887b30c620f4c48a425d878a163210ec8811ca1027e52982e313c6229452c84bf1166027c10e823504ba1fc2113c7930f2e07f652681790e9506264a48226822b295c528861d04b2187c120881909fe142427a8189027e143c0fe892714b2114408a807b0fe2294a08aca49022a09ca0fec69514a607f43f9807b013e) (ReplayFast.packedGroup 6 0x1a3e4ad868e93ff27fc533465b94b2196c4ae84ea948f29443468678800b256c0024a2198de28823fccd9114a635ec30687f89443223c51046f9843a1be251dc5cf105128862b68825066120f66c88a531b0a366441e4911922219624c8c23f04751be67318e4d1cea397c4c888288de31bc437c824c87f704e41fd4a1f8fa21544327426199aa098466b466b827219aa4eec96f0c8124760a285ca910300d451d47e992ae256453346d98b9e1b6c36c84d509f21fa2325ce591cbe192a3e5c6d909f1186e26288568a5b149c2968a648b97151420e4331943e277448e42b99b76277450f888106621f2c15c861b0b96382a415ca21105520ee5108dbb107515764ee8a1f0ab9216e50f89dd10b51b366dd86cc852b287c4ee8881052917c64ee8a1f0be11c266dd87088a3b36ec28e42db93ba0b6a194cdbb13ba287c440832885a7277450f82d28d93277450f86c88b83277450f85c08b8b277450f85c4911f277444745ff93ba287c2ff488d93ba287c446488993ba287c444428b93ba0a2a2b6ca1f0ad91bce50f86f28017287c0058ca71979135651084d489f3288427c4a459b76370a521ca1f1949290650f8ca0947f36ec6e24a3d8a8a14d43204a3b808e190a291ca5b0a462aac28d4a3983ca18e251bc13b0cd528d60a28535083928ce13b811112e50bde50f8dbb13ba364417b482994421b6c41446bb8d760b72516ca4d008628b2518c0e7074528be2588976945b293409d8a2b895e06623c7c13d0f1d28a6089824880ef01dc02a884c944f12bc1884a2592a6296a511c1450f1d28865108a591d7a285c75f4a219d7a155475f45fd999e17f2282c50514a5098613082488ed704ec3b54a1f992e079464c4771998233343b84a1d884a2a642104a1b8b12188a0fbc6bd0d8207da50cc21d1cc5285635583128d130f0c3444a13931614ea507c6990c5928361e1820094170ac414147a182f61e82503c6bf0b9128062df89fd849200fc08a49f7856214cc21249f185620c6a100c03f063907be39e8742825307bc100812893df05144f7420387da14d43ee41f583ea080c09449ef84d2084a180c9dd17d2043c18049eb94a6131c1718340826304f409849df8b1208ea3ecc7d913bb2f0405d8bc283ff32d466486ee83af075c0ff812893b7220c6ce44d78a660fb426b8aab0a451f1649d87c48fbb127c3ee49d38f6626bc32c48219036208412049cf828a26d24e6c70f0e22090212bc33b04ae215a4e2ca5511de158a4dbc4c314a1269e350829089d713ac5838572919f0ab42e88a99084922b612482af08691ffe52481090ffd208e52887130c710da66d283691b4d202e16e8cdf19e9201609d841c80e70e9403983ac8d53056435442dd91020b722e4c8810b91180644086008dff220437f429391020a4a169c88105a51b2644086c885ef220417b464594921912297c633093a1252140c52f05011ffe524803d0e99111e0ad84468f83240405e44098812296a3c7c54104151d7e258840108391d6e1e2866c8913147c24484388e0b32043828c828ddf091c66f45318a620a02216ce59085a396a35ac8bb035622b2325ce731c921d1231dce6b1cda25744db40df9b4a369c06f880a8b7b295c2ed87270395167e34e8ad70cc5113e07b886e819b1c4c3d5406d80da244a065c0cb019a0c4a213c59f06ff022446742f3904629620a6c075046d02ae529833b09c50296122823f14c9019e52b806705e6247c27b80a5015600043ad8a5103961c9c0ce8147138a10742738a4c8153025c48b406785e629242138a09123e294c52b850309ee145c1ba8a55014a02ac52886990152246442a8067029902a62868a4914a21a6421382f31412247c529850309ee145c1ba8a55014a02a4055800106fe130c2c289c5149a139c2f5834f06aa16f4124437f86fe18244f1442785e6295c40e84f70926271452642f590f6072a179ca491102143452885170156029c52989bb0eb618ec213860d1af6091c6378e5b14b236446608c970a0613dc6dd875f06ea29543058de11b96382405280a91c92137c179888114b2137c724850d14a2145c05580a714a626ec3ad863b021e109c3068d7b048e31bc72d8d911982295c64b850309ee36ec3af837514aa182c6f08dcb1c120294000861903962fa4496872717ae0a2c2ae89c5111e1b845268c5b052e18d43ff85c1194a1ad43778cb9196a1bf46668cc90bfa337c37f8cfb0d761c0430082dd0e0e220c6c1851d1b3a3664385883f1b5e0f446e28dc30e4a37646ea8ded1bd238046fe893b120a08747268e631cbe201473885cf09b213543f484f90c52171c73e84bf0c961e3c21d42f385e61b8414b8c77194a269c3778ca10dfa32e466687710dfe1c04383851d0e160f44392844f084a12bc24e8a4d18b639f431a86ad0ada239c65a8cab19921ae466f86bb19f60b7417a898d1b0636746cc8db31b5e37146e18dd91baa37b46f48e011bfa24ec482821d1c9a398c72f88050f81270652b882f138126f6137865090df294c1a58a81051d1f0673886cf0b8e1f02227ca5314ae1134227801910de2182227c44d0b321624044879b0b3e1c4c227486f8b560f1419e42f397ae0bca3c7c15d0521109e05580a714a6296452b850309ee145c1ba8a55014a02a4000881d11de179c337836714921d6c2138a510396)))) (q (q (q (ReplayFast.packedGroup 6 0x20b44178a9b12ce16242b28567078a078c29a82d10afa051412484f30b7e122413782650a92197c42b86ab0f0d2c9e2a8815b0461111e2a8844681a30bec42b826501a2045c12448718aa221c254dc793139a19e2500c0ad01c6165a3fdccb30ff62a021a3c4a5068d16c625085b093831acc31a889683030fb40c0496d87b62432208c8ef0af22a6a0c0c41112da02ec52481810ebb09ec02b875d05c6131c156852f0716026448b40a9820e02a24b6ca49082229c417184c703c625b445285030fd214ba4b6c2ad030209ec4b68a7105c6131c05b852e92db015c52b838b049203f401f833d078a212a3c0c0ad01c621ba312c0ad0155104628784ff0a1a22940488a490fd20a9c538822a83031a3431284f70a2e143452b861905c6131c0c0862509ee145c3c041818bda17bc4808a4914ae163407384c70822237c0c084948f031e045244181878a16140c08a008c4b295c159868d0c4a13d42878a490f0226ec16086ff1382130c2fa462585c6131c31247818d1a0ab4372ca570c322ac442c8a6913822bdc41684c3078a1614500462594ae18643468535156612540bf852f0f0207a43f086e50a9e1f4452c885914d2240457b891f149225b446f85b1010600244f1858513ca1894311452f854e14bc592c17d04552c8e0e6824896431c4c3c98ae2962b191c58a864092e7041c4b94ae38cf22b8c3284abf99be1802142c285157d2c7e2008974860329245eb8300956f36cc3844a7592ea25e42008a748ebf1d7c4ba4595949a09a43a540df81be096c2ca481794a636443068ab685ff09a440b42d985fe0b6258ec81d12f12b6630c8ad896370ef43a14b1986d618742c64b1783ca1c4c28c46a983d61aa216eccc105b92c466fe8334961f26346ce47cf83da1a92140c27105011a5e34b87ce87f705e41fd431f81762722175c2eb063d2c3614586ac961736cc5214b099bc21cf2295c5470a552c1e7278e5f1cee1b3c26c82ff05b22a2c2e384df1ce12c16440822a960701340384ab5995632cc35b8ab4960337bc7004aff84b2072a296ccab0b8a281c123410b820e042c084852c938b23bc4e28add0ced2be604b848c95ef295c48086190b192bce0ac823495e3007451fc0970b150eae13d83aa93370f9c53b460f849a0f2c30747b59032266a37fc16502d21ed2182c6ff06090a4e14983048e031bfc38044d585261c0217fc4d505fd0bae26a82ea8e1328fc3844aef947e376a521ca3f1bb10b3e1678a42852f0a5c521460199f61802520cc8d148124be54a892e95b72b6c52d4a6b94d6295a4f4c9e914b517de2fb8a5094c7298c52d44d789ae296a408ca5306ce015c1a240cd8c3203323b5c011102119fe1fa876a806702e401944eb89d62962090c67f024126fe25889be832b051c0ca4a2980f228a235fc03d0212071402580708b931afc2e44aed88be0e2a2eec1090bb92bae04c822a831f011402c818e95d307a4041820a8fd3020c35246578fd239b20ddca590cae13ac0dd89a695cf14d428d4ae59c0237846f64ae1856e19ca539c26f0cf10206049808082e705d40b9822a911b22342e4423994e639aa034c23100d208e232cca110cb12b7e66f86ba83ff33040ff436586ca16222f8cde11bd10b762f882dc95b714cc19f852295b3240447447e38a6a1f8a56aca5b0a66148c56a841c95af15b435b46bf8b82091c35f4ad582760cfa569ca5715a323bc40e866e93d327a432744f98d9e13e24d0c9a1148129166d88a44959f0b5c3284acb94b60a244a84ac988020f9c4a8452d821a14b2562c61d12d514b61f3852d086918a61e18dca89f313642e384d50c520bfc27c82d895870cec2f54a95884a2a5420f4abf8ade18aa210c4210b911dae0b9876a8e77119421247398e721cec3384abb8a22398a210ca910d7d106e2108ac9083529866bd8a531b221834530420d92ba083255bcd99154d048e5ff812317f92ad61238cde9563295c477881d0cd928ae52680431455047608e8850955f12c450e4aad99f2180244bcc8b148110ce1a78896885310cc2148a1c955313cc19d4aa79b5e2912552c56106252a5e66f8a9686cb0d940524aa18d5a15b254ec1e703d208aa54dc3670b0120c64188a56952f366467a82dd1b0529ce5398e6c952715b465a475f8ebe25e2548c56d0d712a3e2e38a8b8c5213e2544cd851b312a1e6d78a451ba90d766d2835d1b4d20f641e8a448de3320464181dd04b61bc2541cde912152a0667a82dc8cd315b465a8cc8810302043344a7f8b12085253ec4b112f9182652d860908111fe63fc8a4494f70c6c53e831894f314d40a284af07e610722ffc5ff0b9129de2578a3494eb12c451a4a7388ca0922538c05101721d723b5c1eb0ed529be4e4833a94db00040e54033807200ca535c96f113e19b22d8c26d079214c226dc5b109b61e2a4fac66112f51fd629a87f491d323bc40e88e88be727d44f98a668bbf17cc2ef45f78f6217dc57d863c8d931b2430686cc94d3247c504891894c71524295c52b0a41298636286cc94bf1f544864a5d949217ac21f80f70715254652d89ed12a1094e66a825319ad0f8633083e08d1f29643f5868e8cb31ecc32c4a4f94a21a3438986788db33964727864b1cbe1b624fcc09704911f9e4fc864e83ef07dc40347d38fce1f4a525c371013622a236cce770db1) (ReplayFast.packedGroup 6 0x73c59b853500ae0fb403e84c7068219940538b3b05ae29bc28584750d1a1fd4328822b04de01244524a6f87da127424a4915893a1a3424a85eb0676041c27980bb167d229648a82488cf7117c59b8057098e123416b867b01762974332445f8222073c1f6807d098e117c1b38b2888bf127424a85eb09f6142c19d88a48223073c59b805707da01f4263811108be02ec5584111893212742d88a71092a1fd42f5856706760d44040867306420442040c0810455117e59b845f00ae131c332838b0a952976460838a8ccb2ccc282445f86ce2ca2206c0f7016623121eec673057e0f7445485530872078a12bc3b5075d05260a5814908be0e2c2068248839f2cdc02b83ed00fa131c0be85a514de073c12b81cf14de295c59b8057098e23bc5988505068202ec05380af01a2017c460838a84af127450e85eb01ee0cec1c58b3f013e029c1a041cf94de073c1b38b28839f124403e853507da12742f5833b01122cdc50e80f707160f3c2d882570506051c1e6836714ae16940bb81cf0b6202ec18f826f04ca07c4328885705ae050c48b852100be019c06841cf8b0a19ec598866714ba0b5c1e285f912ce03ac35580b50cca05240e7886294df01f41f68b370b4a015c59e8a6f01762ac2537cb371672141402b84c7068202bc2d28b3b05ae19441378a6e967b127450e85eb01ee0cec1c58b3d0ce60c8459f80bb0cf60b5c4924b3f939209bc5674b3d82fa05fc0688081953a027c0404b3b81fa0e2a59cc36716512cde52b8619166e1e4c5234b3794ae186403e853503c6138c50f868d0b092b3e02b8acf01f92cd61a28b33815e0d02598c17d00ae131c33d833d05ae2be61a08af91657029c04f4af981f20d0402f80a701a1190e05c8642943f12742f58355069e116a4e0ca490f5a12323dcc51d0e15044613d81e3114a025c2a480fb0222299224cc49906a617aa2d8c5650b611be60f185490df11eb61b380bc8df3091411b4257869e0d5412b452f953a1ee2233c81714c2375439e8de91bfa0cd419686f8875716241af80a4861f09ec0f18057098e296420982bd0576056c1d5887101a216240df846703a211541e680a484fb05dc3b281be84eb185411541a5879e029204ac1e3012a1eb42a7854914ca09f41328275022e069400342578a5e095a186c30d061e17ea48dc7d9138122e61378b308af722e42bd4887910e22aa43fc2bb04911d063ea87410d29218e42b859d063501f6171807c8813296c38984088c9f296c389856993da2c5222dc58908b6092221eca090b6d04c60ef8130881b022405a440b8f7e110203ec68d00fa292208fc0e7087901f603e8a5b023e28244a982ad054e218c20083f10816103432785b703ca15f42c4804f0ad229c404f838b10fe08aa431c07d023e0a9c15688630262246c03e811f14ae186448089909237015c538809f045602642ad838a90ff02642ad4569898e07942be8589009e090c19d8797141215a443f8a570c32246a4c8ca5b11be16a2431c1e50b5110560278344823f29641f284c71656047c5388057054e168c098809f045602642ad838a823f01f452b8619120202f459982ad14b20f9452b807d0c3224042c683c5017a047c0ad841514b20f940ad84c70a8a21fc4fe80890486264457c81d50aaa218a20ac41514b2296c4b78a1e882b1fc44fe84150112090c4c84b3394b61c4c4f689dc932310644c8820903ca16124c8c419082a15f445ac24313f909d613a8990823f131c17e881115a5046608c811f049115ee45a83cb0b6615ea21ec0ad0879254e52d871312a52cc64d988d4965f02640684b2d917a0dfa595c0e7015a2be2592ca65014a09941074af994b2056c22049bd85ae245a414c2d7137920064c289808e83243416089ba89fb20a41a685ce89c7295c48086190c6d0d3652c8e5b09be20020f4c6770e82158a0c0c9010c322b8c05e870f12d503460bf8b2480fb0b8c1f68a49054e29c454e807d013e04c203ec0d1054e29245388a9d07da0ab429a805703022be427182a7149229c454e84c703d2015c27d855309fa004c040833b069a204403e4af988722cac02f8af896570a9c5248a71153a0fb4115813089fb0a9c5248a71153a0fb4115813089c70a9c5248a71153a0fb4271809f0261138e1f6818101a207a42718535054e29245388a9d08720ab402b8af90262017c11542918522051c21144e3854e29241f684fd09f6154c271809f0261138e1f6813114920ab4538838b05f60d9c02b807d09c50bee17c82fb10951d76183830b109514be12f824883d3292426383ed156612540c0853502fe14bc0f4851b00c203443ae4b2994ae23bc40e85808a570fdc2954af98f5a156c084858894c709ec59349ad8c3a072c4b58694924b0c8457c833a8af715ec2d3407d8582028c454822b013607a403e44898112036a068ca4901a2295a22dc08913590d1e1e285bf13f903461f682e30d1a240402b86190b1a18dc1e280d1003a02b405540d181a200644fe40d18302122448086190c6e16341e280bd0b120d1c2d881e314c6131c22d853502622acc153854f092a259c416882f02fe2a6c11582d10106188c068826f124a1e1a3cbc2c1051d18964548569117a1e5a244c9010c3218dc2c683c50912006400d89fc8913240430c86370b1a02f402b81810912007431244898c32)) (q (ReplayFast.packedGroup 6 0x18e413788e713da28b404f838b0b5a10ac32246ab94a21c4c52b86990be909d6176827480ff024c03f467b893e2012332cacd093e28d2128c79b0496094453246578bd20d0201ec03d0bf5192e153864a896f29241e0859714a612dc052464d8f4a1ecc2e9464b959a29da312c6610d2d1846134845a8bf305142cd44f99cb2393c72f864b1cee13e203ec07d14b5179e13787930c2229322e2cab90685169658989768adb10044d589a307ce29622a9cad114ad14b613781e50cf1142e15883ae83ff1f643708c77112e07fa282ca4d0d02193227eccc11119119e32b8e6a887b020c08843f197d2043c44743dd94a60d0c55e834883bb077431a8a4c86cb296c5048654868f074c2d342ff85fe293201bca4d04d200da187ccab1982091c19442bf9492023c134861085372f5c5248be9021e14b2100c7d90dc231dc44b86ad0ada2ad465585c5048e1aea0eacd7b0fb21b8463b88970d5a15b455a8a810a5a360c23341cf869a173a065c7a1094a1252003c2e3000d01f62a88438800f001c065807d0802254203ec0070196193c0038a5b01961e4c03e8a4e8263166415d844480fb292405d800714b6032c389879300fa131c09880bb14b2032c3c9800714b6131c0ad89530fa213a43b781d50582073c0038a5b01961c8c4a841cf80ae09ec1c580a90a96156c2cc827d06ce026c00188af0796262c340829a8263127434685eb069e04c430c8a56826328941c58acf064213a2065c00700fa131c15f8057019609ec09883ef07ca0fc45638a591492027c0e780a90bd60cea098ca49098e001c15f8057019609ec09881cf00fa12742f58201000e032c0988367132108061a08924839f296c5048a57102623bc2f485db0682123458a80950582026c443863e8263292452c8131057e09ec02b807d098e073c0658a57103a179a0e7c49d14e217ac0e780cb000e296c26383670f5a0c842748200839f0d0424682bd15d5032e15f800714b6295c03e80bb0c3a187c52480cb08020f945638a5904f602a404a84c30fe61ed456140cb949202ec15f800700fa127413d80a9068e295c30f861d14b60c3c52480bb04f602a402b849d098e296450e80cb039e207435843478bd60cea187c3db012a130c3f987b4857f1a3452b8619000e240415f83e51322296215fca570c32001c4808991057e001c52b84e300fa292430c8a5b120212742f58859098e0c842748200857f001c52b84e300fa292430c8a5b120212742f58859098e296415f832309d2080215fca5709c6127452485eb069e0d542c4861914b624042c685f90072131c15f849d0bd60d3c1aa858905ae1dd435181e504de287c31189eb1532020c15e8782857f0d0416082bd0b46213c525420194b6237c4b785b682fb393473a84fc8223051447e40cb867608042cc409594b60f6c21e4007800e292202dc7270c41001e04a8007022207941f6807d098e09ec09880cb14ae02541f6813104f6015c26388ef00b605f404a84c704f6015c05d81cf06ce2ca20bec33d06822cac0e740cb893a29c42f5849501960d3c1aa833b09f628fa02dca57012a23bc08881e50a6a09ec02b800707da131c02d83ed0222295c0be85670aca0c3c4c588ef0efe207453589a3130105f629a81e50a362ac430f817c80b70cf42ed848d0cca0d1421c8097045e092402d81be839f03f4332838a830304f42be40958222295c04a87930e221a340c0409594ae186404a800707da01f426384e3093a17ac554849482fb1c9c39489d7136e20843a040f9827a08aa04ac111012a1e4c3888a570d1a060204ac007022207941f6807d098e14d452b861909c6126407c849d0b6209bc132868d0bd6125431e8355069e159c16b836510ae21c42a48a590dca10e2003c11114ae02540e782bf0e1e1c440be81cf04f6001c03e849d0bd60d3c1aa80bb015209220bec27b00ae131c0be896b0f5905f60be8af8857f073c03e8007093a17ac08881e50a6a09ec50f833b0152030c0628312839f001c03e849d14ae05dc2d281110c322404333858d0bf21aac0e7870f0e2225aa0e7c49d0bd60d3c1aa81e50a6a0d1c2c4826f05a2259c32f4095800e01f40e7800700fa04442d28a57012a1c443c981808447159c2a78b16819709ec02b833b0195073e02b849d0bd605f40bf83ed067609ec065c081124a19ca04ac619093a17ac1a7835506a212640f283ed0a6a16c407c826f150a032c31e82d70b120cec04a890101a20afc1ee86250136154c2c540f98a6a079450f4007800e05f42718057098e03e43328341014e027c068805f14b903e61b38b28800f295c477811109c6015c003870f0e2215e413d866d0cde02ec0e5836701f2000459740078222295c271805711de07941f6807d098e14d400383ed0a6a23bc0f28367067a02ec13d87e901a22b840e783dc800f1994282827b0fd21234068838b012e000412485bd06be016c1b084390a36153c2a482230aca2c945328a85000d073e1c5809b122d044652481110f26073c05d8a46839f073c03e849d0bd60d541a7868d02221e4c59b865105ae0924054445f871609240498916839f04443c981cf017618e20e7c1cf00ae131c332838b039e2cdc02b80fd02221e4c16b868d0ca1073e1b38b2882232cdc1f6807d098e073c088845f122a142c05d8ab08a17044433d805f08be) (ReplayFast.packedGroup 6 0x1c864b48a5a8e33296c50489d88df3006c00c81dc801324244cf80088caf271452a45e58bca191a321c71914a117165078a588b5b1d9c5264287893a0a1a2d2c3351bfa37fc3058dcd0e79081e1038a548b2329443468a9a8b0b2a6c528455f899e25f20c4ca21031114f615685a089eb2c5452d44b7941222c2222ca510f3e2a6a220ce711d5228ea119ca59088a2a7c220406f814a14f4168406580de01941194481855e2a52239c1450a8226cc51144179bee0ef43e1406d80da2962017c02f04910e9652a82b10ec5081e15283a4823b106420b820700e6224a08bc851023a045c2cc4469820e1d221a3c1c5068d115e25283e2853f0a7c52c423d80f201ac11e44278c7a2bec2bf43a78b4a25e21b1ca53099a015c2e289ca86b325341154085810a1f3a194c49d13e10ade04d8370853b0af414e429f857626ea135c68d0fb5097644b86351341068e34d8a50831331bc5268c5b0c6a2a82048c68d149901b649189a30abd016e45f88c314cd00c652c855106c5004e27a850f14a200c43898a490026003c00b80910b220622009ca5100621ca428684f500da02ec04f801300b6295415481a28027294c28784ff09ea29440188713002629343408a5700da02ec2138acd0a1a027c3f482ed053e09240268355007e097452984690bd609ac18a425d856e21bc19e80a3078a21820c4c5b506fd01b6529850f14a200c4389850d0fd20bb40098a4d0d0213d427f8a57159a01b424084690312294c240850f14a200c428687e90e4e295c0e58001006608aa0c4c4270312143c27f84f514a2004c526868100621c4c2138a530a1a295c2f485db027e0e9c2d685dd04910626019822b053e09240268355007e17ac135831480db294c2878a51006214343f4872714ae01b40e5800104561244019406d94a6143c52880310e2614343f482ed0e4e1ca40098a4d0d0213d427f8acd084e0d64529804d00da17a42d685dc80db2b34286850f14a200c438987e90652294c1768013149a1a0427a8a570312122c036845b06aa1c8c15b83c506790626528803100262934529850f0a1a1fa417689d50d0213fc0c4826f11ee1a8c16b825d021217741aa83670f2e115a12ec24908ea02ba0c4c03114a6143c52887130a1a1fa417684f514ae2b340c48a5314ae00cc01c8473015e116c00c85dd03860d9c12e418984560a7c22d85dd06ce06242c6435984920d64310832884d7028c1e2826a8653294c1768781015e2b842398033045506261e28722815f294c3c0834f0bd500c65298a5100262934340850d09ea13fc2878a57159a2924018864304aa1874473832901220bb40578a53009a29440098a4d0d02295c52481090062190c12a850f09fe13d430e88e702ce05a4341832901220bb416b85850c7217d42b28567159a0cec01f80710312027c25b804d02122524060863f013608dc07d86f9047e17a41e68720896f083c469823f048a0f0425b80a50b3a028c0a08a1c831310fc0c48916815f0924409822b00a602bc2408032815f1e0440f8a530bd2195c05782b6903f0cec01984730bd5204e52982a315c11ea64d1891f11b91d2e52984bf057a0d02018ca51002629343408a571492294c28684f509fe143c566824f0c3e0dbc2c283290fd2024411582ed053e092401882a7143d00c6529804d1492295c409881f0bd229542b0808f00620e9405183dc853f0a7c570464394a2004c5268681149213d427f850f0e960ca412186428e971ea41ed80910026293452b8a4914a614342878475091e12444d188dd067600cc2f582a70e9608aa194c01d00320dfc22d88290b150ae6194874305721f463058dcc8f53294c048850f0a1a29243f48a59097e13fc56681311492296452982ed097e0cec43782bd013e08ac2488880826329640988248833b1c9c0ce478384920ab421a474b94921fa23a0ca510e261d3a2e1c7450b851c8e524803f02120352372c1ff15011aae15382828ccb023c524445788ae040a325c26f0dc6082a15bc86f068a01340298249056e08aa322c27b0151190e04b8a510e261d3c16b8236806b00d446445ad89c629422c5c01900d6162a2c8c50d09fe143c3f4822b012201ec121823489a729241e180390bf5068e04783c30749004e00984f50a1e134c1018acd093e28d4073864b1492022412480830f42192c00c80910b220ba45248035028a127c13481a30052190a2c8c22b01062922269c111149110ee529842b84920cec15d886e86b31e0410380f5016221ba08fc35901490326047890304e9028604580d68027294c332801305622952009cacd0cca1aac52b8a4914a2192c28684ff0a1e15942b3842b14b212fc06480130192143c325866514921aac2158a590566143405080bb13da01fc52b87cf129202142c882e30b59028613a81588027047c221843b058202ec159861f0c3a191403f801313da010c05083070566166415884d311390286021807f0b3227f4225838b067601341e080a100e1191613a82590dfe09022d6c33b0ea503262878a490d562944389850d0c72239c13789c7094a010c34c857f05ae16b405b807f0f9e026448b80c9038516b632584ff0a1e1e8413a874b012201ec04b82308857295c5288a09123224a449381cb05662944389804305620ab421587a10f5202dc16b8099122e0e2a215ca510e26))) (q (q (ReplayFast.packedGroup 6 0xd9c52985dd046209541ed89e10bba00540068a9d01061a9427b8513013205a452f82b30a760b7c2d882e3093210941e085eb02920d3c592827f08bd0b7e2ee89e10a7616c417184250b4217ac0a48973146609fc42b42318986072c330819d028e0b442c48aa30962297210cc015001a021452a8a0904aa187c1ed8919153a020c35284f70c4e293408685030a26160416288ef0432294c30f83db0e4e162c4f0853b0cc206744fe8147154508660e587f302d221f425b410d94a60954086866112d5043605d8a0907aa021430c861f04aa236c46c896b002a003452a825507b6246454e80830d4a13dc3138a4d0d02140c04c8727033a051c45c865105ae08c40868015001a295412a83db12322a7404186a509ee140c289809911761ad40e48373033a0acc0a382d1083e2ba420e821904da289409a891705be2372086c015001a246454e80830d4a13dc3138a4d0a06144c04c8727024206744ca814705a2000c5748243043209241368917154604345128497014a0b7e1e784c505bd189e00a800d153a10f2287c9850c4d0f5628680830a1e1a921e9ca5707a60f542c04abd85ca10dc1f987f488a311442114aa9954200ba4cbc73f132d22763d0815911392a2e3d0889c90530074054882908b5170e2e18a8a95470a44550c0e70839011e124838b008e152a3f0c1e30fc12a7e0038a548c1325bc3044a4581761a8a32fc0450086197a4f5c9eb14b5216e524809f0716022c49b40559b9a1cfc42d402b805601542a546c594b614d41f381e300f9149629c84bd00260fdc292458b94920c7c1bf858b04de0b5c3408650896729146c886c484e30f2413884b295370f3c26582de840f081c52a43a594aa0f0c1d24a7994b20af44dd466b802a0a9c53c4405880a19aa54cc3db14b52a06158849d07ca10d419d8a0c93d70fdc4f54a7d9b22294c306870694df0ab412442078786081a1adc35b023d24761b9867105662472511ca2314a126c663786351441147e3b88aac897b147c5668438812b296c04a816909850f5e3be83d6896b12d425e8a648c03006400e89b08313062435c45c78c020b742e34a5d8d32268c4c04a4b906212c423b85ae8abb2fa4524810f0ab9016e02d8df4947f12bc3468a4c946f296415d844d046528be29a83e70a411c0e3818d911b3928ae02b84c706811ab63ec86ac944b268c34c8a7c94471a642fa46ef8dde2a02510cc77112d287e4b5856f13c119ce1738672919b233452842e985d21a2250bc0770716038c1d1462f803a006c29984808c0b0354302862e942b247c5074a139412278a508c8cf0b11272e17189ca8df7333467146f59902320c37a86fb14cd17fe65582470bfd226e52b83c50b19218e258889a907f056c59382310aaa195235dc86314b5171e6c8898d1b3a1c0c41f851d148637b438e83d10e4a380449d821d1cc639d436784d905d62a2c2e38e711cbe39344828dfd0d7637a24f5ca5b0aa2141a150c2a115c1214e26289ea88df10042378a2e882b294c19d84cd082a214a4f8c33b05760a3a4f5c54f05bd26761a7899c840f29540478539040d244652d872706c91ede52d87290b511aee6c189ea8b83170412386ba8ee728443db899f122108ee13c8773047527ae40b8dd480b7016c6fb4603949a0514515445d8c0611724f3c9e713f6191a4f0c69913b3268c4ba49d58f261b8c3c74925931624924e5c49d104d2716258849d12f91d861e180430ec126de24e84c709290f86387892307c1124e4108492935f296c48f872090ef04f443b48bf87ee22fa39dc53304920abc39d489986ca2962438c899093a00e40458870933b0aac18c499183ca294434c85f48bf30a9c2fc44438886155432a498f8176199a4bfc13d002e2a7429a821092db007452982e306760aec25f886e92d30f9c3df84228d17151429a84f482c305842bc868a929b248452f4925903a242248ac1e30af9242634683a6864b24541928909105e0e9a48ac921105a25fa484c3250ade25f229dc49d134614ea47ec9490c7d1826416882f0c11226e48f89a312f918be44d862f0f0d237657688948a7712bc258853b149915d62ba8003082d230e52681770b2922fe25282e3104d22961ed8364913b08ac3198a36911b0aa42cd4889855e0ad41d1488794b614cc1f3807c90a7214c1244881896212741d348718c66243a28ac1e50a29218e504872115fa195242fc90510b72c246ff45158a2a19523c5c1e50e26200a345c68b0f1512061f3848090a3199c33780bb078a0282240c2490b32120240fc28904d506fe13d8057037d0286524838b01420922401c269100507b60f581ed05d906263ec81888663216c1988a4c9027292404f89c88ffb2b9c52d45558aaa285c52c47e9933a0acc18945e18a6a178452d47db85c62852167c2cf19020a5c14c8c5d18b62a8c64147cf8962263a343c2e310c515ee2bd8a4c85231a1c148462582c61892191c32312491f0e0f187fc83ff22240ff46e591121b920b4c16912d91e7e1f6840107ce217c509458b803a162a325c7930c9519665908a5089330b8c24c452b8a56296a140c3c7050114664d7865889f32c1c27c450794b6141c28c4427884e2942349c9e114b502161bb8084853b0b8414e419d8d26067203fc0b700fd1d9e5718a508c2b07843f442ef85de185220bc4171be9) (ReplayFast.packedGroup 6 0x6bc0e0825d0545090612087d91341090662e8299052e33ac0db8293155a0902142c6f705090a8e149824115590a465568292850b147c1494253931620744bb424199721dc2118c40f1256072a112ccc1048e1bf2110c28b0dc1086e67584d503820a5c3ec86e08433330412386fa841b094c37c870508b907ee15685ea8383330400582470df906e63588776836f002c65c86f6835f2fa408782da81bb0e2c06e41ab94b20f9451b419d8a8a14d4349418d923e21520c5c26f0ecd054e267848512f104de3c98a4e826b167c52640db831a062c06d4127958e05243194015802a2922036c49d026d005600a861914ad00b624f87a10929005600a806d14a600b40a98a09024e295c30e861f07b604d452a8533033a09042618625028e282a0d2c88d04e906763f9890d11b606b209ac06d14a600b400a8153024e02ec52b825b07da14d40d2819d035e02ec504801500da00b45298153024e295c30e861f07b6246429a83ed04b606940ce89cf149a1a0445d82af0356236c0d681c907be0b043f987270c4a198404d81471546107c09a844e835f023c1c588fb049106ae1ed83ed14a624342c0824109860d9c12c86250cc2051c20f8465016613240db41a5878a23bc4fe849d0a79067605d8a09002a01b40168a5302a6049c52b861d0c3e0f6c48c853503c622ec1f6825b035e19dc4e8894903561ad408888ab06ce29343f985dd048209243128661028e12745514153833a295a093ca57005a187430f83db03f605ac3938625028e282430f861d07b6054c1b5806d14a6070425f81a5149a00b41f6849d12da17644d181a1122a19842d88589052201342248127037225520fdc61f0c3a0f6c0d041c180da12740d28a4d0c3e18741ed802d00da07040b581a083830f6c1f682410986189433084f102a6051c48a8423048608344d184ea837317642118915048608320d0c61d0341069630f861d07b600b40368a53002a28244d181a5037209d412c81a08373127c1ed83ed0002090426186250cc20dac0a981470ae622342cd842314aa0a8c10689ed0032162448a41a5893e0fb400988270f42019c3e141a1839625ac486419d8c3e20c4176816915fd00b652b81a1033a187430f83db056601b41f681a50c3a187c1ed806d005a05ac393862502a6051c479402d80da005452981b90d3228240fd861d0c3e0f6c05d81cb0af200043f987b504ea06b45268807131600b42c041a5896e1fcc0e584c30c4a054c0a3841d093e23945264135893e293424d8135099e131c26288dd122e0b5c36f86a70ca1049e1608a530f2e0d0409381a4805b0f14420802d0b4d06e650481fb0c3a187c1ed82b300da0fb4529801504b2005c0e585790fe61ed40d68a550a6606e45268681100e079c3fa813d094e192c2d388410b0106de529834100a606da0ddca2b14a506e633d82748343236c0ce861d0c3e0f6c4228a5c81a30b8c06889b6833b187430f83db056601b41f68a530026005450480bb093a0b8c2f58355069e06841b381bb02a606e414181470716067400087f31156026c0808053065608ac0438494833b06740e541a18382294c159806d05c612742f58355002a0f1446b831300720864159849d07da21f452a85330341086625b82c10fe6072c12c81b68383294c159806d05c612742f5834f06aa187c30e8015043206e426181c10b01086650481fb0c3a12dc1ef87f305961f7c12482cd04b60b220ddc1e50e26130c00085350b12116c48a8631027a21b42a541b9893a0f6c15983ed06d6054c4428a55078606820dbc22b00ce0d620d0ca5513ee21c440783a2805b2954299826f0dc611a4444802d049104be0478539021901b6529806d0ed204ba086c1e7120501b6346806d123e04342588977158a295a086c06d025e043448f80bb03421ca432281b700da005452b833b03961fcc37f82b3157a17aa0d0c91f00da1a340d0899f099e247c346850f00da04bc0868015141202ec0dc83f507e6278c21b8a570c3a25ac0e589250b721fcc37f80af02920acc01c8a55062627941e986b107161e4456741b980da00540dc8a57086e072c3f986ff05661fd20dcc06d021a04bc52b80bb0c3a187c4b581cb124a05a415985eb067619120dbc82104d506d61fa87f4834325d45628a5682a71514509406d93461a84393816b02ce058c097891f002a282405d828512ea25f441881e300da278a0a4c2b10d1101b62a284b104b2247c0ce814700da0b040a4850107e600cc0db81b9036a02bc437806906aa09220a4c41d054e0ab41c5822b05f600cc0dc886e825f04345f4828b0dc20a5c005810f123e39f400a8de1141202ec63789e1141e268c34c8c77106206840f18d7b12fa097452b84b1197218744b588db11b21bdc5eb855d04b21c9c330819d1c12052465a81470a8a08942fe8e490e0201b416087eb025e14241f383f31cb206ec2b982210436054c34c84070bd61a2419d835514aa29a441441539cd6257c20d85370562264c52a8dcb0f9e182c53486af0c6a32ac55a8c5b0b8d04be2a288310bb21074211857d054e0ab41c5822b05f6014c433886f06920f041e48153025e02920a4cb1914ad01b633089a300da25541f38450821b186452b401594ae021452a86191412095430f83db123200540068a9d01061a9427b8627149a043428980bb0432)) (q (ReplayFast.packedGroup 6 0x361423481af027e35ec2e684b3097a294c5288a5b09861c4c1238ceb198211645f4863519560dac6bd8e490e523aa4306848906ce3784704860b1bda1c2c70083d1127629245eb810f11da0b4c6e58dd700aa24ac41688df02fa160450480150d26222c04a417d9cb6296431a82f70e7a0cb42888e630e66392426f817c89131a9422c854b14920e2a1b5ca5511da292209fc17b149a296c528834d0346116412784c3004a008400f881914921b540838a53027e1ea452481ab008d04fe40c83670d621604477813f14aa15041c581ab06d628243f988b08357296425f81aa869b29440bd8a4d004a007c013824f04de0d343bc858714aa296c261848911de15da244c49d105a1d6c302434d94920d34012801f04de12243a681090a821c042d48a5908f222b2244ca49020e12221a6c5a919d629440bd8a4d0f2632ac0bf8c5b053226c4659863518de1ab42cf81a30bea0a6c6c28d911b3211443b88aad08d220f425e8dcb1baa37bc1428497035e295472486ff1d52296472d84df0e4a37843058de91c0237f419a821d1cc639d451d834d1c9a3824482470188020f9444c46ff9b0a364441e8d991baa12f46f7871d0606182c70046e394a20dcc30e86788bef294430c85f68dc3023c38f46df8f2622e2366c0b9008d1ae600e801904de1e4c22d8a488d6f231c0ee45d590620d9c333453d8d3225d20e2c831078a19b2027c1c5009e01c222fcd8308bd1416524810f17ae2fa46758a4d0c6a316c2e48cc0829b0b5c0a689168a0329343c9850489f336142e6405180a21df224cc49f146901564cb8054833727e44ef4177949a05dc252819a86bb183452941af835e126a187c405136231720c6c18d14ad0ae61158789027a1752112cc6f0a0106e626481af9b2236620c6c713195618645f48221052e0864379822519d62ab418287270e5225ac3bf861f051225d42678a4917ae06bc08780bb048e33040c6853d14a6364453e8cb31992202c587830f057231bc3228de103721c9c394861f0512294c5248619017625ac1878de10d6e105c70486cc83731fe43068499156e37b438e8e4906ba294c02b8a5912ea133c524804304920cec15d86b903720d0a1aecc5b0892281c5308dd71bd2380c18182490dbe105c588430f9492177408486b1007e212a15cca4917ae18646f08ceb0e2632ac5f48221052e086455687270e521dfc30f82891b22091c66081af0a7a32cc664880b161e1bcc112830514fa294c0c6896b12ea133c70482b906ba105c55b870b0d9a1fe424c8ded1c0224ec2dd86de857338245248bd70c323784675871319562fa4110829704322ab439387290c3e0a246c88247198206bc29e8cb31992202c587818d1cb629643798225060a29f4529810f1cfa1adc6bd87f90c1a126455b8ded0e3a0ae45248269063e092215cca4d18b618d472486c905720c3c26f83d11bae1c946f48e031bfe24ec482821d09f11b7e52c8e7d1c92137c51b821d07ce3aa441546cd99d61c4c655861917d2088414b8219155a1c9c394877f0c3e0a246c88247198229245eb81af0a7a32cc664880b161e1bcc112830514fa294c1ae8ab70e16063452c896b12ea133c08781e51cfa09ac5268c5d1c92200c2248a3707a2372c50383e71d5220ea35cca5312ee12c44ba84cf015e10dc52c83eb146d13e673184f88d6f1c9c394896b0e2607941358a4d13de092235ac269149a09ac52846b39b9622446e646af8132015c1c580b70ab51a9e52b861910b11a9624e866a8d432a9c56f87f683f70d3c0fd466b869e0ab418b464b94a21a6448085f50c32237a319c1470a66282a318c1ab049118961218599142117661f28a1c880b101444b8a4113721ab22e3c2ad1335170600a88228a9f15242a788568b730cec2d0c03f0f0d167e56b880b048d166e44b88390515162e548883908910fe62a089b485e70fe415e82f28467296425f8232831b063450f45738efa298a2b1ca290469157652d81ed110d0eae2a2856286c30cfc292411f823e0d842c4411f823e0eaa29ec28b104a225a125c4510ee108de13b824b012e08da292c55103c6149229dc6ad1521108e260827c883f108c559841e8a6f27dc449451f9982091c28accc9157d110e52c815b0bda110a284cceb149a316c31a829914420a42145c28b112e29044dc8b0c8a03088463b8a411362317458644f1880e2a4c31a8c5c850b1bcc1424291889e114437b8771052113564288a5685b7088416d44c99b6a290a25ecdb515dd126e6da8708893336cc57742d385a61b3224bc98d0e0511a64c68d9e88cb220c381445f9106367a167c2cf196d11761678cb880170b3c0054297852e32da228c2971971113e14b800a86630cc435b444986621ae2203c331196910163ec86b287b71f64370428b85161aca1ebc2e3150107fe0ff85c087ab0f5c52d4373914a296a1b5c88914a90b760ff82dc82d705ac312434982f21012195ca2f14b50b7e13789d482c7077c43b416182c605820b4c3e70f85054e4188152826f04dc528416582ca05a2166c4bd14b50b2e008866a8593100428a42a3801e25fa12ec81b129906de5eb82410fb206dc4d087930d02116452b41b78fb21b8414b8ceb036d090667587d90dc20a5c0d7825d036f06dc151420d98ee083444b41c194a2090434087d90dc20a5c6758bd70cb2) (ReplayFast.packedGroup 6 0x1a344c58b1d0f2602ec369863c8097295c3c98a5b14a629641f3868d103a262c26885ed0b32012c2a8815b0ede0e2c209854b06ce0c84337803f10920d1c038405187860ac4074808b020e025c1d187c30206014411e40e994aa0ac41e18a5b06ea295c52c85330f8e2a3419a809f0f861c3c388867f01d603a44b587c5007e10545298ab9062201c425881d30e56198a3e3ca5505620f0c52d8a590aa20f9c52984cd137604c4430832f0bb91f1652c83e70b3210d42f684b109a11f0e05c857288171914529415780ae29642668355007e21840848071062210dc56781cd095a055c1e783cd065e102a16dc28b10720b6a3dac2d70ca11dfe38e87cd05b21f1437047778e6208743b3c4df1cb11d46726874c8e8b1bf46f483d10dee1c9449d873314320b6473a86cf0e3d1cbe3a28e728a231444732421d843a1cba3a6c21d1cc91c6e6f78e028dfb37b438d46f79bda380a379c6f30df9113e22786f68017002c37b47378de61bda399cea90e6d1b6e75486da8e3f3aa43e5471d9d561cda380ceab0db51b8675587ca840b199c102866c8c0f0d9c16b86068c7f252431f45f58022216a0a6c7b1029905fe387817e8a5f14bc52d43eb87da1c021adc6e114a9047e1ad811e82d70f944e5416782ce05aa140c56505010d262fa8a5085e70bcc52c4331880e0cc20f3c1e70691058e1f5816285870b0c5294407880a101a341ca5912a62b242aa86828e13052415c42c797d2316c1458bd7058d1c1628f8a4c8e0709a40a286ff81121a4a371c6ed0b4d1b663ca89870ca51b566f089a48d27078c29a8a7e8d072964266813085b70b6c44b467793461a644be466585ae01a2222c51d0e190ff652c83fd14f104fe257813e82c30584222464b8c3202ec05446318c8a09220dfc173037d0ba615882e88847012c211423192a208c409b46059af61fda251c1cb148d0a0625182808beb1a642fb45cd86aa1afa2e0c68d13120e9a2d9c5350f05167e6c288168b3700741b4458780320da229ec1e50176291a0bac1750065147e02183c305621d8455c8a268a2b2b5c09044e589663752270cc770b351326042827482fb33040be41c78442092c20681c718b6101c28f44878d1a109a206ca930a3d08a611489fe875b3734585437b954e12f21bcc68d131625e219ac0bb0cf10cb63468800858f04842038cc885872c3c1e541b9906227820d1cd83037101ce52a82b103460ca41438073109905f6549817c851f2a4c56b41ef996614520dcc469037106be1fa8804834729541588533075905fe324816a82f702ec52340af87e61092036c3c50cdd01562c4884e808f0064578403b805200ec2a54037949a08ac3d08036804f12742588a3f12ed008626784bf0a79007e2cc85d880071034012801f065a0f1452880470f620b5c04a840d00060094010801f004e00440068487092229240f1849d07da23b402a80150ffa13841bc837b14a602bc16380a905860cec14740558b1a294c1b380a906760d12023c09503c614d4206817b149a009400f80270346011c04a83ed081a13946608a510006005430c8be9004e007c52488ed1b9605ec0bf8c6f0a0a293462d829913620c041a68d851af6173440b8dd519d611443b88aad08d213246f7800b0dee0c1423281af0e3a01543a7870f049e27340128021113e20b436a81070342294c159806c808f1274528863d149209bc35c8605078a16341b38a530d4a24040234055804e007c52488ed1b96043c7558bd7048e35ec724817f02f6293431a8ceb18de316c65582f70e7e015470183351c120c0c10e89051c9a3994248873309c2378436c860b03dd1396206801f004e29544768a4888433304123842088f31704528440d89ca199400f80250b0e167c524838b09ca0abc04a83ed004e121c23c8a1d0819167e06c83c5103a19b22c3ca5102f6293412780030c3a15de2b788e489cb29440bd8a4d14aa000c4778a6b11c9122629a845a87971834585436b848e1fea1a6c63515260b4e6758cc102fb3324090c2471015000e248800314b202541f684e0806b16cc3e3400382f602540128021003e009c0d18a59149229445268011001e093c01a82d70f62294c0d580a907160924366810300060d9c04d812102fa0f14425417d903a1602090c8ed13fa127419d8a5511361ac409082550c3a08ac44d803903850486144896b09ca1dec09082c1079622ba01aca5303c6294429a817d0ca21ae4137857f0c3a17d45248a590aa20fb412784bf035604c41c58003006a1b543a6894911b220b4341881d05a50cb6524884b0ea20e2a169ca5500da0acc144867702420f2a0beca4914a2093c261864b14a606ac1c5882d0da902560bd8c5b053229340bf89b108a218d46758a5118de0094010801f004e093c0d1834d08b22fa43b88291155a0254328867914922f5c282810f0dca125c6c28469035e364441e8d99097a1b8c7048a5314b212fc6f08ded0e3a396c16b8a490152316c5f48a4d0c6a2f5c087861d1c92137c1e8872502fa207431888b70da907561b385dc82fb137c372883d1d5229844768dd714aa372c6f4860b1596380c0ea413f85620c7204ac24f14b629440d18027003e0084012817b149a316c0bf8c6f069a33ac14c89b108a21dc455682910e2611645f48b0d0c6a2a4c655859f092e091c6608a91140e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a644c18999163908c655f8246841b293462d86350a75073e2cf8dd4839b1a846ea417f9cea05fa0e3ce5b0e62397c73b86db05b2073c38f41c19c9e14420dfc1210a2a2094198402f855e00ba0c5ca19031506f61ed830e837311743b8418b9cea393472f817f843a11020bac355141905ce5f4810f066105b652d891f0d750586309885882af1c7c16c41559096244c46540eb81d61012081ce7d0d9d03f6660824b041a1bea068c6170ea9033654886b70b1502fe6fb87cc80a323c43ce865280971da4028804b000e294a028c76914ae012c02889010c3202f4416882f139a177c459896b017e1dd42b7877315ee23c447587150f0a25ec28787a70bae174c11485f302ba155c458809b127208ea05fca57009601444808619017a20b441789cd0bbe2b2c459883115ee0b145298ad914b22b2426680bf00a2295c4808619017a20b441789cd0f5502fe52684af0086062c18985ad083217b205cca5b13f6254a028ca570096014400e8a5300ae191404b827b0d5e02ec05c848d15621eb419e85d5105a20bc16289cd0b222934257804306260a9c1158173145a09bc31c40718a66142a028ca570096014452d864f14a61a0c2e68231149901460288a53017e12bc2e68071106207ec124407180a2295c0388a53017e05d402184af00ae19fc13d80cd06ce123404c8437045600041538aa513460bd2066ca57017a227c4f040bf94ae012c038825d1562227c4e1862c80e3012c52c8ac900a2294c26683fd053e056c3b286af037d014652b8a4d0d1a033402888db105a20bc2c2405194a6293452b8071124a18340db80cd1b221c1c13d805706ce123404c809b11fe23e47048de11af6012c5348be918b60a2c0878e7d0c16392448484b117ae0c040e389db156e1c2c1e880511c1239245298de10096182c5268a5700e2249430681b7019a36443838d7b021e2fa462d828b06022f5c1b381c713b62adc38583d1121212c45348e7d09be2b241b1843113ee372c58587cd1276087438e82d90dc21b3c73a874d1c9a242c6f48dd501fa1fe2028ce59017e02ec2ee82390e4a1c7416c86e10d9e39d450c893b0f9a2c2c3148050817f3824724860b124a18340db8d910e0e2adc38583d1121212c42e08a691cfa19b416280510f9a24ec50c87310e3a0b6437086cf1cea39ac736863b08ce25744ad816d0bc61db430781bd090d01463068b0b1b96014405f83b7027a10da066ca4d14ae01c406680d10c3a227c0bf8ac481a3295c52680cd0d1a20bc4168584819b38245298de1149a295c03889250c1a06dc6bd804b14d2015c5f48c5b0516043c73e860b1c92263c48480bd0b0212c45eb8301113e0b144d58d910e0e071c4ed8ab70e160f44066809b0ab6042411c80d1113e25044a28947116225ec43e81a081a33964392871d05b21b843678e75143224ec3e68b0b1b96021402881b90139033644f83df10fa06844bd893f128622a205fc051013b14cc487407194a62fa462d828b149a08840878e7d0096182c7248a591cb6137c56484cd13760a7c0ad85510bda0da4124838b1bc212ec2258cc1049638246c8807106ce177405d8ceb026e2ac455682911af629f44ed8ab70e160b1c1e88d830ff21c946cc84bd0efd01c613d80570aa60c8c01f8071039a02741e783cd065e29941e48786813b177420a8831131d01ce00e84d480971da40258a57019a01ca03cc4710bc901ce025871300e616a400a813680e7296452a807305620f0c025871314ae1e4c03c83eb098209ec52982e3146e18e4143864b049101e66758a5909be396c52a80730562012c0e083c31af62fa4110810f0e26295c3c98dcd1c9239f4346817b08c201e416b8bd705b61144529851f0152316c6f084070bfa2ab4232851d013a0f9c66082c7034638243a28dd50ff1027652c84cd088628dc2cc86af02ad01ce0258a570f5201cc0258a5314ae29640ad84c70f261c4c31c861d07d628dc02b827b0d020cd4054827d0ca21b0c09a86490af21b4c4c5898100f31c4c1b781370c3a0a22039c04b0e26295c346898b04a62c742b8892d03961b4c3c2404b8f26295452b8a5b0a66012c1f680790c3202741e1849d05d2294c171868d00e6243c1bb8375067e03443be81550c7a13ec332409d89c601e652d804b07da29542998a5300f208f43888a57020602fa03cc3c3093a0ac45058a7105c601cc487837706ea0cfc04580d100f602741d184fb00f208d2081c8e50206248424386d102c108f652b8793017e18e4081c89f11c903f620382d281d720e451040c78dc20b6205fca5914b6012c52a853314a60ff41eb80970c8a02e42b9406b8c92198a025ca57009618644808667105e20b44e687aa8097295c52a8a5b0a661e4c1e182b10096022c08383a300d6294c02b80fd0e1e1c444b5827b0ab612341b3898e8097295452b804b124a296c0428a53017e03ac063805081fb1a340bd87b5020503ae52b8831124a0f0c299890f018f295c3c9882f105a2734523889f144902fe02b827b14aa021449282b107861a3429983a709620144075890f07462ae418880bf018e278407e889f0ba903ae15883c300a214dc074c03f06aa0c42028c2b107ea0fcc21b868880971a3452a8a5b0a661e4c52c83a506ea056c2a8827b00a2296c52c8a55074a0dd402580970f86102a025c04b14ae) (q (ReplayFast.packedGroup 6 0x147c528871314a62934473874105ae192c37a476b8176035a2b4ca510e2611e42b446d194a21b444734767910e0cec0f5877d086e219a3b2c4a503851d5628286488e9b2a243068a868e9311443774747882a1d1a337c7b9161619ba3a3c3030d061812361c0490261040e38f86c3020507364858a91039910ae2158a5a8e8b00e418e470b9c12182c6c8870b088a0f44302893b1bc21f32385cb0d0532288422e84bd081a33041618bd703fd1bd652c84bf05c60f9424e82b107ae05d42a2870a8b7329642a883e70b7204c236dc067054e1daa364c7b9034619be1e887cd0cdd19d61e8866f9276181652c8e5b09be055a05fcc6f17d208940dc8aad0c16382452b89db161611141e88157127602fc580866f150e2f5c47888eb0fee0fc437a817c8b0729641f284bf14ae04c42ee83670d622b4c285447b96161b6a119c37b0be217f433a4161925624b44b7816082e32964119887e81b3022c3a480d904de11ea0b7ca5502e205bc2c1835d1b962c0454386c90c09177e35887228837187c30e889f083504fe02184af03f60ab409f40d194ae18643c689010bbe1c3c06888688e7f295c4728733913e2ac2332c7ef0b8217d433243f381d21e0a0a4c533121e05241f9465b90c2196c074472f903a1ef2395cc6f149a316c31a86ad02f91c6e41881fa806b262c01a86c88df712c40fd46bb94b2396c26f86fa8c5b37a4724851d0e360f44316412199821aec090424d9c121c1c161851d0f9a0932364c6c914a91bee7048445160209320eaca57103a154c0ea86fa85270a4c395471582121c52395ce09092e1ee41e887250ae20b6437085ad143224ec3e68d9105851c767048469161611141e887250ae20b6437085ad143224ec5808a871512364227ecde91b962954704851d0e360f4449d86711432242c3988df51bee0ef42b888d109fa0b62126c3d104991c5601f835516051c364b685aa8e1721cc09846fb8d0a262c3cf87bd0df625e21b6ca550fca1bd44f9836c8e032c3434446fd893e051455487dc8df7133c09846db8be22a1c20a867488a306f4637888f08a11b4630e861f05111b3e5f4822518de0fc4228c451104a19a2365c189021d1b26477836c806b00d452646bb844a31bc5268c5b0c6a2c3433446538c162c022b4c56914b5185e15e82748b9b1b8430b85cc8baf1d44329859f0e62175c35d82d88d8739243f746bb8e3e1734724872e80170b3c00546b788ba002a350c0eb08b91a56270845c8d130a3c09042618b36161c13041cd839a37a2341cde10cfd17f63e684150c1617f233fc511082a37a42d24671927619c228cc8ff0a31106e4fa8a1e818f0dec6bd8a610a2a031a13cc27912b2106a33cc7cd0ce919c62dd86448cb720c4440424d8e4a24ec33840058cb60014126467587a224ec0ab4671943215c42d686658dc20b62329ce590b16137c0bf45e586f615642f683d11b9a1c9430585e4818f105449d85591bd20f4422180c68c9313e427246459c92184a316c93b0c2518a630585288c2f39c43b3872e82af286410e81568c271d443bb85710c260b6227ec63b09f9055e2ad85ad02ad15be4be8979105e15ba309c6e10b5a040c26f8e590fdd031e10e8751018d0d861fd83608c1f37846f445ed86f62a1c2f884150bd917f66e68a8685d70ce42b982ea8beb39c42e645f19bc2126a118c28f046117b61e8893b0bd917963e685711276179416c41bf995606fa2f6ca19043a031e2e085ad018d179650c84fd8b5a1b8214ac2dd09fa361414a45e3801e17d2075c3db01d606f2270c225044213822ebce770db5173e73b870089b339dc26c41039cee040a2e6ce770b9d171673a86da8b8339d438045ad9cea040a2cfce4f1cbd162e726874688d3361423445739cfa2a3a2b8ce7d0e39156e73e8732867339f419c4559956e1bf224dc49b0df9147628e86fc8aaf2adc385454989361c2a29dcab70e1914a624d870c880f101c2fe44bd952617f2259c4b3097914562598dd68a232a9c6eb450f84de19e2277c6c914a506fe27781be80e7006403942d385a622d2243c86b090d00ae0158a5282c3058452b41a1913e0682285c2d313f90ff61fe8a5a85230a4452d427d84fa296a068c0d114ad13c62c5818880a3262402844ef85b613c2274c7a1117d0dc672f84191c9901d604b891700ea0dc226ac9e714b5134634c89c5004e1b2c4bd896a89771334274436385760d8a243c7e90ce902fe4508de1017d0b6e16d81bc8827006c2094451880e33220e3c7431c9e2aec0e3444392161f4420c443194aa174c218444185ae03fa070c25d01c2075a218c5f30ce110ae29485490599108e1e6896888331cfc42f44158be21c6a108c1450a6a08445378a7688270064211440b910a1a521fec7290ca903366558cc1048e033450343f5803210521dcc4371609097e52989f104910236046825f077202d21a3c49d003d0cc62158a52865f294c02b8363114e21fa191ccab18b60cc4405824686431a342ac431b836a10da189c1e503c616a2187c79711510bd652888e114450b4e24e82e3055a0d3c18d41f587ce1712020c3550081075e2b7862c805701340158344825324ec0c5400583ea075c52c87eb02520012148c9e50fcd0a1e2778a5a841b31bc106413f838a0c42020c041027d09f648f87b713c208f6488896a8477) (ReplayFast.packedGroup 6 0x5f419a805f012e08ac2c182591589021e24e82e307ce15441e1837515820ca404389f7121e1df40b5844b046e1e6217fca5706921d52085c5f502150b2e52c8e5b09be199205cc7410cb202e20c2ca5114b61c4c1b783730c3a239a0c1c2ff14a2012c6378ceb0b92320437c81dd030a060c37f42a5894a010c17183c30f5e115c1c3837d06a20d4c12881c2810f0fb424e82e9076e021c19f4277962237846f4406b80d6295a0b6c7b90cf1049e2228b0107a224ec3928a190ae216b4085406b82da01ac09383a514a608be3068a5100960d245f48225021e372c0db8d7b18de33ac6f08a690c16364438387b9198206e455689db16161f3472483031c1224ec309890b1bd22a1c3fb8bd70e9105b624e827700860a9424882ff00d605b41ca82a515561244528804b0692294c13b82ef07da268c34c879307c20b2c53b861510860acc54586ed03420574116822f148e1b74388805912d627021cac2a5092209dc021849d05fe01ac0b68a5114a609dc17783a514d2076c29a82cc854b29441d2806b02da0fb453485350a45076e3c983e103b509de528804b18de0d241d2806b14a62f5c1f88e090c1a182c5348be90d2a0894110810f024e372c0db8d7b19d6293428280fd069a093c27c84e51c922ab422f8b0108ca14ec49d83031bc22984139cde912161d443bb873d0e86162c2e785cd05b1088e001803283b728e4536877c82171b8416c40d597d231bc6758121044501ae52c806b0d8902e616b80a880d70e945298a5914a2012c035834917d208943068e5b024e372c0db8d7b18de33ac38989ed09be392405c83a5024e2964529806b14a20d246e5860b00fe12bc56481db1572035451b82ad027e132c25c8337066602ec085854a81ab396c52c84df14a638241d2812700d6294402583491b96182c03f8e490c1a33ac0878be917ae31bc34a80d518ba101c5568d7b1b22276c58581b708ca14ec1e88725022a1fdc5438b01127628642d6833905b215cc73887ef121637846f440b98c8e02e450281b9155a11940b788311b2202fa0b7cdcb1af629440db8ceb00960d245f4822518de1c4c4f681b9155a1194305807f17ae043c66084510dde068c22286410da2317452c84df095e010c72d866b1b22382438583d10de2055c0b7893a83b735ec52881b719d6012c0358349021e2fa45eb8c6f0d2a035462e8407155a11941d2812714b2294c6e5860b00fe12bc72484df0086183472d866b1b22276c585853b022a1fdc5438b011c120c0c49d8725143216b419c82d90ae639c43f7890b1bc237a208aca51009631bc0878be919d61b9437c870303b903565298a5914a201ac1d2804b0692137c0938dcb0c1631bc5eb83f117d21a54112860d1cb606dc6bd8ceb0ee20d347248aad034611946c884450fee2a1c7048b0107a224ec3928a190b5a0ce416c85731ce21fbc4858de11bd101fe528804b18de0d245eb83f114b22fa434a82251cb606dc6bd8ceb149a14143b8834d09f213947248aad09be11940d1860f088a2c045888303143208742d6833905b215cc73887ef1c12242a035ca5914a612fc171834900d60bbc06a8a5b07ee15440d5829d07aa1df41c5856709220b34354852704ea027c04c807f122e09240ed85b881ab01ac0218a5106921a641d28a5314b21c4c4f6887307ca06ac14e838b01aa06ac1c58a59053a0bbc25f82e3002613a43be8099016e203403f8917049216e413f81da81ab190420789dd1256072c2bf8a730eb60b5c08a85fb01aa01940ac809e83b709dc38a81db04e501ae528804b18de0d245f48695074a182c529860d1cb629640938dcb036e35ec675877102422ab40d18465088a01ac7048223150e2c0449d85bb09be37843928de912162aec2e082d90dc217d472487ee80d72944526879306921a641d28a5914a612fc38989ed0e82239c43983e5066a0b5c32581310b061c544b38ac50dda01aa127cceb0d2a1dc455681a3069a2f5c44742238a0a13e20beca510e261a043c986590e820cd44de412794a6147c0938a5100960a944d183490446296c0428c6f17d21a54112869914a618341e181b71af633ac5268c5b0c6a1e4c20d877107c22c340be8a471c922ab422f8711056214cc2328a1f0ade196c12784b1015e141440484f9096637842a485fd0606298428a867f1bd219147048442854b0a941118a5903ca221a152c2a50446296c5298a590eb2294404283c30f261d3c31c82d70c961d9a152c2bf1499088e52883a514d20e944f68a510e26294c1118a530292293415f42238c821b44382414994b229441e182b10e82239c36882d70c3a192c1f3853309a20fca093ca5305c6049c021845706a60d441d287af073e0e541ce82a50eda0f0c52882ef0bce15a452d808505021df44a7856704a21d92093ca51074a1db452687930ad2296c0428a5305c6049c52883a50eda29343c9856914b602143408a5305c61dcc0f28223084e10ac0a4849d11da14cc12d89f7076e0b340ca85550d821af43478806885729443b981e5149a0e943b687930ad2221a111ca51074a1db452687930ad21dcc0f2842b14b6088c529808505c60f0c0a482b10652135c32583510aca09dc343477394a2293452983a50eda1e4c2b48a5b010a0b8c3a7863905ae192c0a4c3c3093a05223b6ca590eda149452d476d94a6))) (q (q (ReplayFast.packedGroup 6 0x1ec177805e80f729440028713103a296425f87b115ea0b5c526898b0f2604dc368817b0c96260409886c10bba169c35880451095017e02f83750a2e01ea02fc5510b1e07b402f407b913a0cfa035c5dd026100f604282ef14b20fdc2a889eb03d607b43be833f0c2e0d6415082f30a460e6c1cb838b042e0e4c3b5879b0a5a00f41244065910e157402fc3e90ef900b62e087ef02150016528802d000a296c38985a8800b295c002802d14a601ec0358a53000a2944025834900ca29543058d7b036e33ac02f8c5d021e31bc5f48695005a29a45eb8407155a11946e582e300861a9408a81a3088a38242528cc102fa13e42728653127616ec5308e491bc209ca03dc07b0a3e294a03dc22f14a9019617783770502100c15284c500fd017e002802d14a6147c52a822f14a21a6401683e100be01ec528804b0f4a294c0028349005a1e4c23c8e090a3e29543058c6f1af618340878be9044a372c1278de10f9a24ec5eb83f1069a39240db8ceb0d2a1dc45568465088a0f441f68051095e0f8428c80650aa239646c88a190e621fdc5438a351bd20acc48581a10fde08142e7846702150196528800514a600b428f8a5505c6268c032832d130a1bac44f866d0ea60d5c34889570405019652887a505ae0014529802d0a3e295417781db05c601442578519008619341e989f3090e011c396806480f72944002802d07da1a641f0842703420acc24c405f94a220bc4168ac50b09001652b8a4d14a2012c01680051c9235ec0db8ceb18de316c14c8635144206e455684650f2611e41f089a314a6183434c8349083614645f484270c7204843d2871102d6117c192896b1312382410284671bc2141406340059af629440db8ceb009631bc62d8299149a18d451081b9155a11943c9802d08f2268c529860d0d320b8c1f6849d00be182c70480d101aa1cac282845f1c9212cc29483d100f615542a88de114c21f34288893b04e6372c1e182b10c6623b44fb809d0fb6197c34e825b12ca1ba4002407b94a2295c0168a530f2601ac11181db1c92182c23c860d00f612741f682e307860ac4194838f070227dc04e850706a21e6c11b85650ace052c343407b9b962a1c32982771c12182c016847914c23784139406594a21e4c52b802d07c2294c52381a1056617ac19d40618566068202fc49d07da294c1718a4d14a21e4c01689a30d3201ac52a83c315820ac431988ed02ea0ba452b87db0cbe076c19f869d125e25945058087013a1ba403d825b011600141d185550ac500b652b8a5100960d245f48225021e29640168a5b09be39243898e5b14a618340db8d7b18de33ac26a81b900be294c528802d00d6296c24e82e303f61c4c52c869900c229440168a5b0e26294c34c87930da20cd420480b90dea2952030ca4d0086147c52a895112a6103c304892b0aaa072c3ad842714e60e2c40a85fb0a160b5c0a4815900c9017e556846500be147c52a8dcb12a605bc5028831017e364202fccc114b60d245288d7b19d6293428282c70da213e422f840906f6373453085f109ca1d1a016c061005a295c528804b00be294c28f8a5517ae372c52c84df1c9231bc1a48be90d2a043c7048e5b0c1a06dc6bd8ceb0c16035c02f8a530a3e29543058061005a29440258c6f14ae0d245eb83f11b96296426f8e4917d21a54112810f1c12396c30681b71af633ac3b8824f069a2ab422f84650a760f44392857101960b6206bcc5d080e2ab423280d708be068c29d83d10e4a15c406582d881af171c08a40cb8dc216b450c893b1bc21f32030c06b0a1a29440168a570096017c529851f14aa2f5c6e58a5909be3924637834917d21a540878e091cb618340db8d7b19d6182c030806b0a1a13dc1388a530aa2032c528871307ce12bc34c8793066a02e43c187150bba07640c8842280c331742038aad08ca36444ed8b0b00c214ec329827707a2286439285ad05d639c43f7890b1bc237a2030ca530a3e372c1f384af0c1a35ec54387f7022a05142e8402d94ae2944025806b00be294c28f8a5517ae372c52c84df095e39240218c6f06922fa434a810f1c12396c30681b71af633ac0d5838b1bc2182c0c184bf05c60f9c25785510a1a019c27b88bf04e2032c016817900c201740a480d701b6099c1e089688307060c529851f14aa182c528804b18de295c1a48bd707e2372c52c84df17d21a54112810f1c12396c30681b71af633ac3b8824f069a2ab43e6845f08ca24ec2ab85bb14321c94165890b1bd22a1c3fb8d90830731742038115155a117c0d184650aae1f341e8893b0e4a2864165890b1bd21924660817d98ba060a0a4c275013e017421f40cb84fe2a6a03fc2e306ee0dd414080cb0ace0a9202fca51009631bc52b834917d21a547048e5b14b2294c30681b71af633ac3b88121155a117c2328e4909be017c0b582ff02fa017c5298a4d14ae05246e5860b00fd0bfe6f085e482fb29440258c6f1af6295c1a48ceb17d22934090816b00be296426f8e49036e1a543b88aad08ca117c7048e5b14a6183452a8dcd029217b20b5c50509f1017e52c84df14a639246bd8a51036e33ac0258c6f14ae0d245f48695149a1dc4556846502421e4c2a8806b1c12396c34c822303560e2c6f0808714aa372c30581a30f720bfc3e683d104ee37a43928a1912160b2c3898067026e) (ReplayFast.packedGroup 6 0x195c45e837e80cb317437282c30d761d342e48cc080c307541b48c5d0dca3784126405b806a2944002800311de1b6411d8ab10aa6187430f88f900b500be5288005000600d40178a0f113e2ac2017cd9114a614cc528804b000a000c0178e49006a23bc36c834917d2089411d8c6f14b2396c26f8e091562154c5eb80bb0c3a187c1b388f907e209042ee8de100b6018431780730142192c51983c7077e0e6413f87bf152901861a48be90d2a08845288ceb149a140428280fd069a037c5448aad092e2c3c2f2405b94a21a6438982890c8611c448c403594a2000c002881d0d3200d450783a7113e211c336403594a2012c637800500060d245f482251b9a01945eb83f10482294c03d8e0914aa1a54087881d0d3208ec6758a591cb6154426f8e490c5e01fc62e8407022a2ab424b805b14a2012c0018349000a2f5c1208c6f17d229641128dcd00ca0fc4529807b14aa18bc05d803480b7109c33682d70f4a1ecc47a806100b63644161874d024d01fe6e68065000600145288bd7009631bc1a48be9044a0fc47248a5909be396c35b86950442207434c823b19d6262c07e834d08a62ab44d4807f14a2012c637800306922fa4112800517ae0fc45298a591b9a0194120807b14aa18bc05d803480ff109c33687a511ea016c6f0829280f729441a48be90d2a08846758a4d0a02141449280fd069a296472d8aad092e137c06f85751c921c72039c53314b21202032c0651b9a2954528804b18de000c1a48be90d2a043c0028699047633ac3898a1509fe190c7248bd714b2396c12084df00d6293462e862f080e045455684971c12294c6c882c300e62944002800300d6293450a8a5914aa18bc05d803480e718e4213879505ae1ecc02d8061088a1d341e884150e4a24ec50c85ad06720b642b98e710fde242c6f08de880d7294440e86d104d5019652880050006207434c806500d62944002800300ca1a6430e861f03ae0a1c52c406b8cda01ac42383a680d70a1c52c406594a2012c0018349000a29545eb82411c1237345f48225021e1a6411d8c6f19d61c4c50a86431c92294c6c88a591cb6154426f806514a2000c0028a1514b2295440e80bb0c3a187c40f8a4d0c5e00d2032c639084e04dc66081b90f2a0b5c3d98a4d18ba091c2288aad00b618bc4058a7d058611141e8872500c21d3420a893b143216b41758e710fde242c6f08de880c333040878a51009631bc67585c903ba078c023403584d2051404787ff0d2500be20081f48007294434c802f14aa0014477800314a200d428c881d0db2097421381cb113e1c3c38b81670ca2190c2e9873880a31f5c1b6403587da00bc52a8005006a29642a88a53097e06ac1a48ab1165202ec1b385dd0e0604c2017ca510d3200ba01ec27f10a500be042803514a60bbc201800314a2109c2fb80bb0c3e014400a8533093e01842b3802f06ce177401e81e5139a00042648a8b0cf60abc0508249070602a411682cc807b29440018427017617dc2ee85330ca21d3c137803d000222340e581471246059a01ec49f0a6602141778403050213243d0867b02760abc235819f033202841248141019e00f2017ca51006a294c17780850806000c21380510c3e14cc017870f139a0004264867b05660682017ca530006109c02880050ca209bc40e8a5100061d3c01a80850a6600bc12c81a5028e248c0b3402f893e14cc04282ef0806072c039800109921e8433d813b005d018656d8ad504b20182028ca53006a0bbc1b08a58807b0efc1c88250806b00145288a4d0d02000c3c986510e1e1c442bc803d149a1a042808a5511de1e4c2c088ff156200d44c5805103962b742bd856a807b00f45288a4d0d02000c3c986510e220014213861f0aed0126544805e807b29440258c6f000a293434080030f2619440f287130e1e1c44529853307da37846608501021e33ac52c81ab13d6221c2ba80df071618f422c80bb058e262c23a8e49007a373420883850712177420e8435028e036201ec50919d6293462d82990c6a28840dc8aad092e2944340879308b21414234855714b2137c72d8e0916161f3449d85bb0e4a2864165890b1bd21d346c84003807a295400288ef000629443d987a515ea012424f881d04ba1b642a9866d11f21dec44f81cb0e2e19844d3864d14ce10c411485f3028e07a439a82b304f101260018049000901061618d90807b0fb45298085000629443d882d7000a010403282ef093e268c534855304ba2ac401e8367039602ec325889f0cc2177439d84ea80cb2944002804100061cfc526405f8c1a0dea020ca5300be0bbc24f853307da0f0c17182b1076e27dc02081af067e047202fc003000a01265288a4d0f262bd440e898b11ca227c49084db0b2100f60328375067e1e84354400394b20fdc2a88a510f620b5c0028a53097e01ac5288a5314b22bd402f800305de00f4032833f09221aa2001c05f0a66294c52c83f70aa229443d882d7149a1e4c03d83750006141c247849108ea012452c855100be0fdc52882d70f62294c526879300f60dd400185070922058a024c33f013e0122035ca550aa62ac41b380bb0c9601aa001ca59097e0fdc2a881ed0efa14f400180a90d8501ee29983f70aa213b42ae888700ca124423a853d0093012405488ac80bf021452981ab071629641fb85510026)) (q (ReplayFast.packedGroup 6 0x1860148a590006292400c8134806300a452c811d000629240bc802914b21b6c08e83e714a2000c29a80131492133c34c85510302028c00e82ad069e113422a803100a608ac06c806104aa25844bc41798302047c09ac01d14a214d40f1855113de0244051411f83020cc208ec02914b20f9c528800314920d9c2ea85e90eae226c46f86db019604d40be8327023e0474144825502f105f60148a5902fa292209ac2a3102500a652880030a6a292448f80150306061c5298029026a20c4417882d03c6130c065845b09ce07ea0c8c3670b1904d6009891f13c22942014c0131492247c0c38a53030603c438a802906aa042401f8a510d1a0054001853510aa2784418882d03c61e1c09a84c31136032c1b3854b013e03043e441878306294400a8013123e03c40018a49149a09a40a28043095e180c0cb89e11062294c0f1821303f6061c3f182490182226c1b3803a8307294400a89c68303006400d85aa82fb0cec2d0833082f30cec29a8a490db61e1c433803f01f221d2078c0f114a105be48f89d8829308740e0858b0b5a39c419c857305b104d60098a4900ce0a741538a5910c617aa08fca490d3e1a14301411d94b20f9c2dc8787137e00fc2d940f185ea1a9a06fc0df075100f652681790079038e52980bb063e05ba064c367102201dc07d409b80ae026c04b833b10220c3a051c1e3023a09240788a4c80b7295c2f789010916226c2df850a807b292452682690df9004e528869914ae032452c814907da004c24c87a91499004e52881490bde295c00180130192296400a863706ce294c01e85351492078c504805b01c604d42ee835f014604f40a5823f048a047c33e826d02e214c2051c09f05522ac452a405b9492295c001805b0566295c0018a51029217bc0648a59002a18dc52983670a6a292400c801b009a04242ee86cd07ba02dc051822b027a05f40648a5914ae052452485350006052c10f81e70f5229320bec6070afe1a8c4e885931171016e0a480c914b228241f6813500b61ea452641718182082a09ac53503c629645288015023a116c1248589149a09bc287825b05a21a8c4eb81f70269052629a8a4914ae000c52881e30192296400a83a1093a294c0fd8699071605c41b38901029205a419d82490bd6177415380c1018a1f2404f414994a2294c34c8a4914ae088c24e80c914b200541d085b10a6a000c0f1850b05a627bc1bf88e30296293413280f10a06153c0a4808082e3294452986991492295c0648a59002a14d400181e31136142c1bf88e311be143a0b4c09706fe238c13780c508821a8a0a4c2a70bd503b648d8c6f19d61ab434440c994ae078c52880ed14aa2924047852500ce0ddc29c8a530aa20fdc1e180c9002a241c0b4801d0486178c0a440c981da29545248a5314ae000c292837700ce29440f1853901922934340855101e20f5a0b4c1710492044c51840f194a21ae447b40ed81e22944393825914ae03b430c80150176294c1718a49097e0fdc36d8a370716088c1158083013210fc48b82d7019d03c66f0860b02d2295c0018cab0aa229345288a53000e2924076813b19d6316c14c82970ee22ab431a8c6f0c320a6c2348285092e18342ab810f002a396c5eb8be90c3a02ec1238e0907ee004c660829506f61f3449d85bb09be1f84392896b0b060dfc1c08dcb150e37a44858abb1b220a546e58a871bd2242c277873d0e86167c73885f509b20b6472485c281db29445298169149a1a042a881e305c605f4023824311ee08d413781591392204c07680f10e9505f65298a4902fa18dc44d850a82fb0d9c171870c82d3292452b800307f6294c177816900ce01941154169802605a2001c0031491035606a854a82f70fdc24e85b282df0b8c25f896d0662177c2d540d79392035a0b5c4c314b5052e0ef818082932bcc1154141821211fa09dca4d0c6a31bc62d813b19da18645f48bd7021e0b7209dca4d0c6a316c14c89b118de1ab43444127881622c2090c93314b5035e39180d6823b09a422d407980f2296a08ac019003a116a085c49f028a2a843ee410397d2043c16d40fd94aa0cfc10340e5963e1fb2070cabf0f76330206fc0e506b5036e724866e81b312c446740d7893a1e0a06acb350715034e0d18b0b04c22b7a068c28f011502861238cc11956088414b82190141033e05c8a488097012c52440cb84d2024428740c79af6183410d8706817f0a2c63786350e0102e6137826908c22932050c28b03dd027655d87310ab6040c16c406d94ae01b4069408b957e091a043ccab04420a5c112877118de293462d8635161a08c203fc3c314a2042448388d3148d01ce20287bb0cd232ac03986ac80f71a0434d859480e7012c63740658a6a189a030ca59026216644df842480b7080c073849880a3023c136853f041d012e0258a50805b28640164035949a09a402187a2805f027c3ff400394a2001401a800311de1b640258c6f06922fa434a8225021e33ac3058e49005e372c529805b1562154c5eb80bb0c3a187c6c888ff11f20fc412080e100a2296472d84bd0aa2137c556806114a2000c01a800500960d245eb824119d631bc5f4869507e2089401788ef0aa623fc36c88f900a212f45568a7d14a62ac430e861f01c2364402d8dcb1c92182c087806514a20014558864b05ae187c3a789cd0faa) (ReplayFast.packedGroup 6 0x2644300407994a6011c52680071b9a0ef46c88079018e37843dc82e30c1a35ec09b8865003a131c6558c5b1c122fa402b827b05163304050809706fe1eec4ed809d1202032204ecceb16162f5c180814910161f3406685a91276073c5308e5b0b76106439e81c680f32074353828d0c6e0d9c083827b01f6025a023ca49013a01e40258a53028a011c1fc8a54813b2924704807914a618340258d911c9205143b483f914aa372c4e380091af6031c6f0860b0cde276c6758067155901e603c8a531492147c0c5807903fa33ac529860d1b9635ec6c88005048e31bc65582cf0432330452a80eb0f762afc4ed8b0b0d32028c08e896b02de396c0638e0910161fdc54386290ca624ec2dd8029013907f66e58a5500f200140c5824718de32ac1678a530c1a36440638d7b1c12392467581bd0ee2330455687bb13b6202c1e587f7150e18a432983d1127616a430240798316292440e89c704762954102866d11ea1a640ce8a73011e1a642398643084e1ecc03c418b857e295452489c7000a09a40c585a90cba1c8400481e50a8a180c2fc843d0f41062e15f8a55138e182c6e58e09000a091c6378cab059e08646608e5b14b2294c3068d91018e35ec72484df1bc21ee41e88ceb037a2ab43dd89db10160f2c3fb87cd150e24ec014818a82732934134813903f908261218208843f1a341348a4c842f202c0ea40d399560a6414b82190c163784704824719821ab40188a2101a22a440e687bb13b6034c3e642138c3218f20f4c2c515ed04fe5268035093103f61a7813e802f004400b80fc830b000c0c241c183d207042e240138466004c2f2420f88f6004c2f640e1880a03820aac1551491033602580cc84170f5c524414182822922103c2231491080e06e891083ef049c38c41f58e82296a0f7c8e714b501260248a52826f04dc52d41ed80061022068ccab01a107ae1428a7c837f31bc44781be836f1c940db85ad03d307a416c4005800a29220f4c71f00261b82004c00914b505be0b78a5a805b004c01641e7802609ca0b0c16114b50776009862c83b7004c27e41d5802609320e6c0130ce1070600985c0836f004c2b841b38026184a0d7c4bb14b506960098286833f004c297405580aa296a0c6c18d14b506763c58a5a82cb059452d419980261b120cbc013059906263d48a5a830f004c19541838592296a0bec0130ff905e625b8a5a80fb004c03e4163802614aa0a9c5bd14b5052646f8a5a826b004c29041319256296a093c92714b504763948a5a81f3004c28d40f1802610e206ec92914b503664968a5a81471c9c52d407f950e00a2033c3db049608640de8297009632aa030ca5b0e5213d2023c0071185002652b87a900262924023849d123e26bc50483fd122225ac52982e303f6001c4d1832d13d20a44004868d07a61a9c1c586e70f221e941c68a450c7a01640e5854b0fe60d9c093400994a6295c48f8013140616dc0f28a49033a1ca43938047092625ac00487790d721d6c285400980262924023891f140616dc3948727000e124c171868d133e27140fd8009071625ac4e983670f6618f452281cb0bba152c3e9824900b2096c0d94047923e268c4d5801314ae28241fe823c8077276c20b866e8027004c52b4031853228843dd8e091bc2182c35681cc805337843058a82802b027c06e401394a200540018013149200a452a808f074a019c28b83771006293434682530076275c495892d04de128a00aca49005229540478535074a0f0c0338377002a027c115803914a610dc4338a171095005600185350052295452483a50a2e0f0c158885d002a144c4018a4d011e04f40da841f0afa009c51489d700fd00560148a55149220741e18003056221741d2837700ce078c416882f098620c40478535006200ec065861d002a0a245298a4905620f0c4308a59087629243b08a4d0d1a26fc384403b89a61e3c1154031803a178c07c85b4805300a452c803b089a007400d8a5100621874009861f05120f9c34c8a53008e233c5258330808f29242678021137e18ac38d403b9c12182c6758003195603c45f48221052e004c524810f14a200c45eb8771155a0a1430e861f0512063405d802914b2137c1f38e5b0a6a0e2c5298d9114fa078c2a8803b14922b4c40e86b506ce177422d403b9af618344ed803b1bc2155c030828914a600ec1e683cf14920e2c52c80b904da099416b87bf008e245c3f8824902ba087c0a082d10d6220b434b406188b6055421f871507861ac40418dcb10622b1458586db04b21f341dc893b035216ec637872507e206fc3fb8a871bd2242c55d85ad06720b642b98e711c921fba01dca490bba092422d897305ae02e2018ca53002600c44e38d7b1492086c6758003195603c45f48221052e043c5288bd705b61dc455684651c120b8403081c5023a18340148a5909be0f9c66082470f76202c22f8d910fee0dec314803b099a062434c8a071c92054c53083d1096214542d980e90ca63784158893b0c1637a46e5890b014500ee6bd80131492086c6558be904420a5c0878bd705b61dc455684650c1a091c66087bb1016117c6c887f706f618a452c855109be0f9c72d81310e2a00ec04f81631bc2182c3e6893b0b761c940d48189140e298428a8de912162aec2d6833905b215cc7388e490fdd028e39e87430291)))) (q (q (q (ReplayFast.packedGroup 6 0x5643b7405385560d3c0478539025e010c53d831110620b94255846f067e014c1d74091804600c452983c3011e14e40f184cf0122008c0188a530786000c04785391b2220c440e899d086635ec06380db0072010c184812d149a316c6f0868d137e100402983af067e3824065842d19560a6414b859b003a091c724823919d6330410c8aad080a037a048c091099e00c429c811301ce0ebc1bb8ab101b60afc526868d12f212c418d84328123032426783891562036c07282bf012103260758699019211f424180f881d7133c06d82ab0d32039206fc9db0f762a5c00940cb880203aa029c08f0a72078c1d883b5070203e40788151029e2c92011c0310786000c047853903c6037c1ba837705560e8c07a8113056a02c401183670baa199c31b8319007208ac12c819312d60f7c0d380cb0f1d008e01883c30006023c29c82ab074602c408980f501be0ddc1ba80230062294c1e1808f0a720aac1d1811301ea037c1bb837500a620c440e83190866036c01c84b104561a642af840101d5014e267803114a60f0c047853905560e8c058811301ea037c1bb80ed099e00c429c8a530d3203241ee846d00a602ba076c0db0d320392011c343069620c4011822b021a064c52689a30d1a039423b80ae81d704f420f40e592f22c7c55740db88da121421940c981ca25e204eca530d3200c4001858903c614d4024814b04de09b413282490c7a23dc16b80a9018a02dc061809f0062153c21b801715621e1a023c1a50332011a024c1e30911011e279824880632f5c6c8809d008e293409b80550c6a316c14c89b119560a5c3b88c6f0d5a0344587844f060a29f40348e0914a629246608031014604744b586a70cda2fa41e2810f0bfe2a240248de10936032400481891b9a298472481cf0c1a1a0c39e841907a2142c58d85d6819302746c88031014604744b586a717d233040238a4d026e015431a8c6f18b6292408785ff151232ac14c829713621dc422786ad01a20c1453e8b0f0092378424d82471c12296472d8e4909be0f4402d89c71b9a073c20a893b19d62864277837102fd016e6bd8a610a2a37a437b893b143205fc22187ee8063011c5268137048e33046c8809d00aa18d462d8299136232ac14b877118de1ab4068844f060a29f47048a530b52296472d80310b5229640238a4d026e2924065806914a6150402d89c70416127430082e90b460a741c0837e80b7373402d403194aa372c4e3860b008235ec72484450c1a1fdc26f83d1150e00c4329812880b7032404e8047149a04dc02a863518b60a644d88cab052e1dc463786ad01a201042a085a91cb629646608a49089e0c1453e80690d1a38245298e490356137c6f0811b0a3a0f4406d85ff17d2264402d40db9c12073c20a8de9127628640bf87ef1216110c6fb8a61114218da064c09d008e293409b80550c6a316c14c89b119560a5c3b88c6f0d5a034402085410b52396c52c8cc11492113c1828a7d00d23824529865502c239245f484df021e17fc6f081cf0a3a10546f483d1127628640bf87ef12160ef4105409d808e293462d829900aa26c409b8cab1982091c3dd820d15bd01a60238a4d026e32ac62d80550d1a38246c88a5300d2373472480c904a6031c13e809c819319740238a4d026e01a47248dcd1956316c14c829700aa26c43b8844f1c12364466082470f762afc1828a7d013b0a644d88cc10f760a5c3b88247157e18d46378ceb01da1ab42108b0f00822a240e785f1082a19d203ccbe9021e0802034c9c71af636440238a4d026e015431a8c5b053226c465582970ee231bc35680d113b60a3c30580091c123924529860d1b22031c6bd8cab1982091c5488adf0fee0dec31483d10c0a24ec6f087cc80ab294c02b8a4914a609ec02a831314b2133403483c5038a163457b8367091a2cd40c08097049101a60238a4d00f201540f2868d0afe01a440e86d306f101a60238a4d026e01541898a5300f237846758cab18b60a6414b8771155a07ac5248e091b2235ec30689db00d2023c52a8dcb0c16036a034c05519d6011c52681371956316c14c82970ee22ab46c88d7b13b6294c0ef81e1086e1834189807903ca1a342968a591bc207ac2668a491c1217ec01f8039082e168c3c482bd068206bc1b386470b1a1acc06d405584f629240238a4d026e294c02a83670baa18dc33381490b1a032c2d483c514b213340ad806901d6188c47e82b680d3294c26689350aaa01a40644055808e293409b824700f2292462d829919560a5c2278e091b22294c7248055014604740a4896b19820864480866d17d212341e2810f0142378404b830514fa33ac5eb8301064613c4587809d140e006c54480490472105c24d87cd07a224ec0ab83631cb1027630680cd15120274524865d001224940138a55056203a4124409d94b2396c26f801280ab294c2d48de114b213340238a4d026e01e452480cb1c9232ac62d8299052e38246c8860d013a01541fa811b10621a9c5f486af19d6291c21b81eb17ae1dc416f81730646022c52a8dcb161e182c33740eb94a6090c064c33b0b42097a04eca5305760d3c1a1405580aa178422d4079949201e404e814914a6131c17188110675027603c8047149a294c0038a550a8216a41058a5880f3294c0238a4d000e295409b807902c224040a480cb0a86) (ReplayFast.packedGroup 6 0x364405280c70c322fa45eb8323080e1fdc55689db00c60dec1e887cd127606cc0148a870a22372c5308907070201cc1bf80af0491029652b80271492013c04c4091821e06fc1918091042102660018a490042011a03fcdcb00fd024653b82fd0d7d020615883c3011e06d419f80810a6e01c2027c0911062071404c8ab11af6364452981c5106205046758031000632ac4808be904420a5c0878bd70ee22ab44ed82e1013e04f417186990a6a031c70483550c1600fc0848587014a2ac46bd8d9114a60714418814119d600c40018cab12022fa41108297021e2f5c3b88aad13b60b8404f813d05c61a640638e0906aa182c01f81090b0e3924064804f06461fdc1bd862907a2268c05640a58ebe392415880c91b96013c5858323088a1fdc1e880a4812300c429a8a531b222ac40638d7b009a1c541aa8003007e006c00c8787078a0f041e481e9067a2fa42d5834502661774065849d098a0c5c1538091013d032e72c8a590b0e0f0c6e58d9119d6000c6558221052e043c5eb8771155a276c58585351c92032c0a283230fee378406940cb8006032c0f140d3950e076a065c0c502e102b652c8e5b09be02b2064cd911956088414b8771155a276c704860b037e1fdc1bd862907a202944d18a591cb6137c056c6d5036d029670485350ebe0ac46e58a870ca624ec01481b2813b042401f809d14a601341aa82e3014a0d9c1a2846d15620c52052c109007e027452982e306aa23a43c3409d8176212a04cc98f0281021e010809c810b0d9c2a940799bc21f32039cc6f0a09018e2ab85590c160eb202acdcd1bc21472022ccc106d500ee3dd80a4804f294c528804514ae292452a83c30562009c48086190cce20c44308022804f01cc5268ceb008a295c0358a491af6086c62d829919560a5c6e68be9021e0a2c3b88aad08ca330412387bb1016068c0138a0717ae1122013c045004e38246f08d7b1b9a19240ee841914c1009e0398a57149201146f083a51af6086c52a82b1078639246e6802700c6077c52884370062218430c84170109009e52b802701922942013c07314ae29240228a5505620f0c0138861082e37847248dcd1af6086c042402780f201cc5268831135602b401388310d4e2942013c073149a295c0358a49008a382403c88311bc235ec10d860d14aa0ac41e18e491b9a2fa401d82e505c2295c418807914aa2944013805501320ae201dc0870d0a05bc52584651b2203a401d40ad93462962042cc5b053229340358cab052e2fa43b88a49021e38245288ceb00d2063455685a908ca2f5c19186c880ab01540c6827b107d01e652b805314a101b640e805304d5011605681e300e6293452b806b14aa292440e872f131616bc200868512f201e436986c7099e15040478a37008a051c16888d50b12032c5284045949a1cbc035881d131616bc200868512f2133c51b8a49011e198c16a826f008a286c03680bb0109032e483863c80db02cc03640ad80e629344c58a57103a16bc0298a5080f301cc5268a570e5e382403c84e314a101e65eb807318b60a645268a5700d632ac14b877118de364431a873714922fa4043830514fa01e458785051c922a2430680ac80d70014001806b14b5032630c8030817f17a408f40b386ce24042ee40ad9b9a296472d84df041d021652b8a49011e20742b085fa80e7295415f4053826203640e58030804700c429a8021049200c400181e300421844526809d0d722332010ca5300a6207401080fd149900860428053103a294c0118a551b963644059802314aa02145298053103a372c6c880ad010a00845298053103a07ec51284010046295407e8c5b1c9218d46f08d7b0436182c6e58031000602bc72c8cab05320a5c00e82391b22166c1238cc1043201cc0708ceb042d02ce52c80310c6a182c0638de10f7235ec2cd800301fa0f9c62d829f18de034a057c2bb099a113422340ad8c16031c6f087b91af6166c018800318de18d407e8c5b01a50296675880a812302940a5408580a6294c40e834f00420214048805314a6207400e83670b1a0f142854091869602b424e85ea810b294c40e846d03f5014e029808500462ac452a408594a6007433683c50a15014e010802314aa014c55884cf14a61a6404240538042294c029809100622804057869914e902be1908a4c81231a64042c6fb12f1014e52980530576268c52c405380a60d9c05e405394a60d3c1a54021804629545588031000632ac418802314aa294c5eb83db052e02f46bd821b003a0b8c02980211cb2296419983370c16372c6c8859b048e1a6411c80fd055a22045268c5b036a392421b877101323784480848d17d205cc13d8abf19d602fc0ea4021899e0084200869912f212c42d940538062294c029802314aa20c452980bd06ce0b8c1a780310d32268c4f08b1f110221ec4908535055a10940da8ab1038a02cc21b8311068609540c7405394b20f9c51b402394a600c40018539011e0f0c0118091010a02cc08980e701ee0ebc1bb8ab10d32014c526859710620b8c21b856d01b60322042c02314a60f0c00e8ab10a16294c1e1802301222ac41a782ab0d32037c018853910620b9417080850456032c4bb84b1015d037e4ce8433007212c44378031078614e404782ab057602c452c83af067e032c33b40db910206d2064ca590aa2)) (q (ReplayFast.packedGroup 6 0x153a02cca5714a2009c24e83ed00720a9c50e85350ace01640cb8673028610bc52b8a4914a2009c00b82a705ce127452c8a5104d22934132826d14a6215c39f85ea80b3295c5248a51004e12741f68039054e287429a86ab028e0b9c000826504da029c24188c514a6295c01385670006215c19d844b08c613cc52c81cb113e268c0b381b109d500e652b8a4914a2009c1f68535093a2a1401c8a4904d22934137806b00b2018a01cca55074a0f0c41b82b106ee04f41d1822b077600e418e8077126d01ae4668a5680c72964529860b1bc229246758a57000632ac1348c5b05320a5c5eb8771155a0a140878be90646125c5288027093a0fb45268e491c12001c171860d040e01cc234806307a201ac6e58041013e24ec0368d7b0c92079c530406d949209a4526873f14a101ae52482b102ea020202cce491c1229246758a57000632ac1348c5b05320a5c528802700f609b429a849d04ca01640af896903f2112c2ec83ed119e27dc52a8163090601ac5f48771155a0a1408d8bd70646125c1c5875d1af6151c1138df71b9602641e881a3043e098c660823500da11240ad8c81140e31bc17b864900f224ec6f081e680f7159c2a6818680b32924542808b078202741568119015a24dc52482ad023202841e0814703f204f4115884b0c160ac46e582b31492294410f8a570246137c0018cab04d2316c14c8297004e33ac542826f1c92382401f830b0cbe05ec5eb8d7b12ce258c10d80b90ee22fa455680930646119405a81a30132049404f83d1020203fc460893b00b20b5c039821d0dae18f4324807b0cc20682056ca4914ae000c528802707da14d41568119078212742be884b007e189204eca4914a2022c050821f14ae0f04013849d04d22934542826d04de14d40da82830bb2051c0fc8117126e08ac425809d0cbe05ec4c58093016a04ac2f582e314a5028652483c114ae2944013849d07da2a1429a8a55074a20dc1588377027a0e8c15c83bb02561d12045ca4914ae09941368a51004e14d424e8269149a12d43df896914ca1a340d28a5714922944013849d0bb20fb4467806b07160bec26e806c80f7382472d8029005901b652b8a51004e123c0fc8551046a295c5248a51004e051c1348a4d04de05740ad86ed0cc606544b3896310961b74358805901a901ae5248a5104d2293413787b114ae2944346821280d312740fd406780f61a044a54027804e004c0108a58804f009c02981ed00622f5c033824719563304379861917d2292408782db0f762afc1828069031a02b40478dcb0042296426f8e5b1c1239246c88a7d00d60b0c0138de10c1605b2035c10f05b633ac02240699c9201a40138a49149a316c0358cab00da35ec10d836900422964009809117d22f5c660810f014205cc224824708ca2b7c22f8e091b221fdc045837b0c160f44302893b1bc21f32036c02100da004c52c40b98c321f02057c367030101a6034801300422962034c0af00d229240838a5301520b5c52b8031031a02e44894069817601a452b40af94ae1864034801300422962056c02700a625445248053147a021a052c1e30229027e3058ae48133068c22240639bc2018a045c37b0c51021e0a2826913660442011c0890411008652b8e090116000c675802118de29440de81b9155a36446558045161e11740f58a53004e182c0438d7b0c1a1fdc1bd853b004633ac0108c6f14a206f40dc8aad1b22022c0018cab008a2c3c529860d1af61fdc1bd82471982009c524861917d22f5c3658a0714c2145432980290399008e52880271492013c0114087804e1ccc507402194a62944524802104f6026450789e10cee20c42588a57105a07ec357809f0032021a04fca4903f6009c19d82490bd6013c38a82a70176072c0d482590771021e32580868043022c04f8a490116012c29a892112460ffc34c81e3004e295c245811515620cec48081e9017a20c43c3803f0041027e50789e10cee20c425886990096078c0138a490a6a07ec52b848b022a116c19d803f03d20c52010c0210091026604c80271492295c44f804e8133295c524889f010d024630c80308117294413e8a5680fb023c15881751435004e0f1801314ae000c1f38a530a6a292403e8dcb011e0f0c15887590f1e134c2fd8813013e0cfc01f85b3049210fc07884ad0952095c2a6889480fb01f46bd8a49021e29447248a530c1a295c29a802707ce024401f804f0e2a042405d86191096022c1e083c9028a29dc25781d905e225a41e781808123295c0018a4900fa35ec009810f14a23924529860d07ce084404586190131022e7048de1004e182c10d8ceb14ae000c6558bd707b60a5c3b88aad08ca1ee41e88be90646068c3e6893b036600a454387f71b2101f60098a4914ae000c528869919d63924529860d004e182c6f08cab07ce137c5588ad91b22187430f8bd717d20f6c0488297050a1dc4556807d063e023c483830d0b6501f66e581d503ae396a009ca49021e295c0018a5119d63924529860d004e182c6f08cab1c12137c1348a85149a316c14c829700fa2ac40428ad9124a364405d8bd717d2396c0b98323080e0a140f5808b161e07546e5890700262a24039832f04f501f652b8003195629241348c5b05320a5c542810f14a233ac1f38e4914a61834013860b1bc214d47048d7b00fa) (ReplayFast.packedGroup 6 0x7406780970299006602f8a52802f002402981ec801329240038c6f01222fa427086b70d2a002431a801918b62c3425e840d060a33040878dcd17ae07fc24b8017149202440048a550a82009c529818500da01ec52c80bb05ae02a41054017995617fc0208055005e2924048810f000e002431a801918b62f5c5f48c6f0bfe32ac7048a491bc202445f4800718de043c00c8c5b001218d40ff8dcd1b22073c6f48a89002e39241238a5507a2294c675893b09de006c221873d077a0092017ca4914b2137c0488be9000e31bc087801918b6002431a8bd703fe39241238dcd1b222a240e78017060600bc67584ee805f37846f48e5b1c92169450c80a30fde382422140258e86029200dca490786292401380af0a15006652480090d02024452a8541011e009c13481450142021c36f8a53030a01ec19a82ef14b206ac44682d710f2168c03a8248801329240138a55149a02841f581450a82294c1778a49149a09a4047888d0216168c10a82430b1200f401740079492006c0f2804b004e09ec0038a55011e0f0c0048a590982056c529896d05c6011400c803f02ee04242098181004a241c469871506aa02fc34083cf1646074c0e883e3094e12842ce806f0cc5011652c896d02b609ec0f2819a801329240038a5507860022003ca49004e294c0038768803b07c40f9841c8037294c524801b004e00745268177049209a418f80bc803b2924013800714aa023c00d80bd01761864483863080372924013801d0036009a00eca59003a1274156804514921da4013800714a5011642e83eb0226287200eca490786295405c87688037007400d82ad068d00560228e59017a187430f80630566009c529801505c612fc17c886f058202644d640459492364400a8307018e35ec70482c5004e034c03382a70066168c30680770562372c15682b31bc2182c3dc838b006a01145248099018a01dc08782470c32187c30e81cb17ae02743f988db007206b40e48b2d0c75011644d819101662404124837f02d222f41d540399492040c63786a10ee2330401c86cf0fee2afc0238049127616ec55d8725038217d472487ee806b02ec05e4021949202244f7808703ca1a2a00aca4900420ab4153801514a20ac405c8a54802b293409c8035008609a400a805d0c2900ce5248095006500260048a530042034c528400980422924004804b1956294c02b8d9114e2294417184c70192001c52a8dcd011e392442e849d0a82021c6f080c5013202ac0ba8c5b1c120a6414b805103ca168c0498079011633ac0538a1d106e072c0dd880f101207c41c58bd702aa0d9c2f48405009e02046bd80c70ee201145f48301127a24c43dc8aad05861fdc0668e591cda0f4402d405194920b8c24e81750b12131c528827b00ae012c03e805104ca026c1c58249011a192c1d980b109c6032a058ca4911da1a1c06180b081a729241588a9f0ed1032e2f4848c81630f3c082409b818a026a055ca5305c6007405880aa81931da452440099492294c52880270012001c3b440098ec62922001c00300110246001809080c3000c030405b8006016a062c00307b100c60018030817b000c01840b98006002205ac00301b9014e0018052815f000c0c440ad80060482052c0030bad028e001817e812b000c04a40a18006067204ec00302c9026600182028127000c0c1408b800607da040c00302f101fe001872080f7000c0fa407980060d9203bc0030c9d01ce001815280e3000c2ed8a5a80db000c0f7406b800605aa032c003024d018e0018a9880b3000c051404f81de03cc1a0404994aa372c0d1809e808f01fc52a40179bc2005a01dc62900a900e66558cc1048e00ea016c2c511de142a00bc5fd06b9004e5448d908007295c0018a4900262934032801707da04fa00bca57004e2942009c013004229445298a57040e12741718a49002600e452a873f03f6005c0018535014a012419d803f009e17ac46482b3054e020c4b881a0802700e452a8a59002600b4528800714a500b600b803914aa29640098a57000600b452b8ab1103a038a016cd7b09be396c7248e090c1637846e58cab18de0b3c1ed89b119d60a143b88aad14fa1ee41e8872514a6364430689db1616027c49d802d00522a1c3fb80448073295c528802707da2924001808f002e127441b83c30562287409e8a5305c605d401c8a57004e081a01cc33f00e2044c0244017802e078a012c35f009a0f3422a4017949200e405d80c514a6009452b8a4914a2009c52982e30072030c06280bb000614d424e8269149a09bc00b8047002e294c5248039017613ec1d28ab100b1011e0cb84f30676142c18e82b1055a295412488ef0cda1a0438a883510661b8a012ca59034a292452b800314a2009c1718a59097e0fb40cc8a37008e13cc28580af0c6d005e52b8a4914a2009c52982e30072030c062849d07da09941368535026a005c52b8a4914a2009c1f68a530a6a04d41348039149a1cfc02c401794aa005c41b82b113ee04f418e8143033e186c012849480b3295c5248a51004e0b8c06180c5093a099413683150a9d00e6529806314ae29245288027093a0fb401c82a7143a14d402c8135028605f405382e704ca09b403d842910ae2312031ca4914ae294401383ed0a6a00e400b8059093a0a9c09a82e704ca09b452c806d0bd6))) (q (q (ReplayFast.packedGroup 4 0x1652480270012294c0008a59016a01940e582e3002e001c01080870a8a0184310833b001500060298a490012005c003801514a6009c00981ab04d200b4124800500b2000404180b710f10006524802714a6001c1fd82ed009a09d4000874b03960cf2002c009000e009c009814507ca127c51e841d149200d40138a5301a618346c882ad07160ac46e5810f048e296472d84df1bc2182c05e861917ae1d747048d7b000a031c3dc8038802b29240a2826913de008c0f28a3c8027294c00380170042004c00a8a530026001c0138017012200c405d84bf0042127c0048085005609243c0801e802b0cec005401385c6009a003c0070179002e5248009004e127400a85ea800f293400480b919d629240038c6f002e32ac00582cf18b60a64526863514421dc435680d1060a04ec24b8619053611a400980190076006c04f80088037292472480271c120f440048007002e32ac09d8a4d0c6a316c30c8c6f0536296426f8e5b0c3e24ec50c80a30fde006c035800114a600a40e78dcb093a0ac4171803302ea007c15c837f0702185200dce091cb6392449d8a5909be0f4450c80a30fde187430f80ad0aaa294c5248053002e002451e8007149a18d462d861918de0a6c0138a5907ca3824655813b017600a40e78dcb093a0ac41e180d70416) (ReplayFast.packedGroup 2 0x340014005949200140008a59016a01940e58401002e001c010814507f2294c013849f0026010c0e1800b018202cc44d4003801e00440018036802725240e58027000e127c00488ef0c6e188448e8073114618fa005ca49004e0024529800114b202d403281cb05c61004003802d049201a408580710d15)) (q (ReplayFast.packedGroup 1 0x1c0008a59028a127c15385cb00fd000e004800114b202e45248027027229240048017000a001c0008a59004e000c2d1822b087a151403f40039492) (ReplayFast.packedGroup 0 0xa5714a2009c00183ef000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000810008440000040800010000000000000200440200004a0010080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000810008440000040800010000000000000200440200004a0010080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000810008440000040800010000000000000200440200004a0010080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 40, 53, 55, 58, 77, 86, 90, 101, 156, 175, 182, 206, 210, 215, 228, 235, 250] 0x4000810008440000040800010000000000000200440200004a0010080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
