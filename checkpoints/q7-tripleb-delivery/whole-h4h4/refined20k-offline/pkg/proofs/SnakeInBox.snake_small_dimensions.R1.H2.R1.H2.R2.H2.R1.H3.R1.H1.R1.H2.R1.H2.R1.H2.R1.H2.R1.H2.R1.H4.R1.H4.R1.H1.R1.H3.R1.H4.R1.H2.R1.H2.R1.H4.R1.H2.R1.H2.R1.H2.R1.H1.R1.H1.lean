import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb615429813) (leaf 0xb5563234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e43b839) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842e851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21642b849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15229c52889) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea35469855)) (.fork (leaf 0xf21a433829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1742d855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61ec39853) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17e2dc4f897)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1aa1d42a853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635469893)) (.fork (leaf 0x10a163) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x11218f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee15c29847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x19226444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda13425845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629c51883) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3346284d)) (.fork (leaf 0xc217c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722844c889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3ac668cb)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe615c29813) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3983b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ae354698c3)) (.fork (leaf 0xd619c31823) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e324638c3)) (.fork (leaf 0xc21642a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2444788b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xee1642b847) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0xba1542681d) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xea1642a815) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee39c53867)) (.fork (leaf 0x104a07) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xf616c2581b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45288d) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a631c61883)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b42682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb155b2b4)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b899)) (.fork (leaf 0xe616c2b853) (leaf 0x11b806))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x10218428821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4b88f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b21642b849) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xb215c29817) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xc21742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1aa1742c855) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1de39c63867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19231c62889)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x12681c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a224447889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1d439863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x20238440861)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045e8a1)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623445883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a839)) (.fork (leaf 0xea1742a853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f470881)) (.fork (leaf 0x13e25c4781f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21642a819) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c43786d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13224444809) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x14e29451883) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3346588d)) (.fork (leaf 0xc217c2d857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d83d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba35469855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e821) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ba3344e88d)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xb215c2a849) (leaf 0x123816))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15a2744688b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3582f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de33c6384f)) (.fork (leaf 0x10aa13) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10210418821) (leaf 0x112a23)) (.fork (leaf 0x1ba2744681d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee19c2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb355f2bc)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe615429813) (leaf 0xb6565234))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e434859) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021842c851) (leaf 0x12b826))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b21842c857) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f821) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xea1742c855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10d1c7)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2b45582d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3746684d)) (.fork (leaf 0xfe17c2d857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac678cb)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xe616c29843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xe619c31823) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xf21642a849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b45588b) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ae1642b847) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x18624c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1742a81d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1aa1642a815) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d875) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1b616c2581b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc4087f)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2444688b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe17c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb255d2b8)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1a616c2b853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e234467851)) (.fork (leaf 0xe61ac33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e2844f88f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10e1c5)) (.fork (leaf 0x1b21e42c857) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10e18d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45689d)) (.fork (leaf 0xbe1642b817) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3ac568ab)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xb215422815) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232462889)) (.fork (leaf 0x1b61ec2d853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16625449883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61d439863) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631461883)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19623c45883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec598ab)) (.fork (leaf 0xea15429845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469853)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c470881)) (.fork (leaf 0x17e27c4781f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x10d18f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee17c2b853) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61ac2582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13a2540e815)) (.fork (leaf 0x16629451883) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1da374688cd)) (.fork (leaf 0xc217c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee39c6b8c7)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43683d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4c821) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xc21742d84d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc31853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d44e895)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xb215c2a819) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x620bc1682b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021842f851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc5a899)) (.fork (leaf 0xe615429843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e43a859) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021842e821) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca31461845)) (.fork (leaf 0xc21642b819) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde1b435863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12222408809)) (.fork (leaf 0x14227c48821) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xba16c2a81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be35c4f897)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1aa15429815) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1b61742d81b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c428831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe16c2b853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xae14c23817) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbe15c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19a3144684d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21dc39857) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1be36c678cb)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d454839)) (.fork (leaf 0x1a61cc2b853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c31843) (leaf 0x12c828))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023fc78881)) (.fork (leaf 0x1be2844f81f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xc21642a819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e2444788b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xb215c23817) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x14624c41803) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa1d42c855) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2f45688d) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a632c61883)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2444688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45b839)) (.fork (leaf 0xb615c29813) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c234467851)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2844f897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf21642b819) (leaf 0x124898))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45a89d)) (.fork (leaf 0xee17c2c857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ba35462895)) (.fork (leaf 0xf61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0xc21742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x111195) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x10e1dd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2ec568ab)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xea1642a845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de39c53867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5d03a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a232462889)) (.fork (leaf 0x1b617c2d81b) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224446889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2b45582d) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15623c45883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0xba15429815) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635469893)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f460881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0xbe1742d81b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ae1642b817) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x15224444809) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c69857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba1540e815)) (.fork (leaf 0x15629451883) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3346584d)) (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de39c678c7)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43a86d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21a433849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6334658c3)) (.fork (leaf 0xc21742d855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2744a893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61dc39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1be33c4f88f)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21642b855) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021842f859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11a804)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a839)) (.fork (leaf 0xb615c29843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e434839) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021842c821) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21642b849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3783f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1b235462895)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613425843) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d636c678cb)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3945a8a5)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba1642a815) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1a433827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1101c7)) (.fork (leaf 0xf617c2d81b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61dc3a873) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2b45588d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15623445883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c63857)) (.fork (leaf 0xe21b43582d) (leaf 0x131832))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xbe16c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ba36c6a8d3)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d44c839)) (.fork (leaf 0xe616c29813) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1b21642a849) (leaf 0x12589a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x108a0f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde14427847) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1642b817) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18628c41803) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e821) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1742681d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da394668c5)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea1742a815) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235469855)) (.fork (leaf 0x1ce19c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e3346588b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2644a893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc31853) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17a2b44e88d)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a324628c3)) (.fork (leaf 0xc21642b855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1be17c2781f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744681d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45a899)) (.fork (leaf 0xe615c29843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x10f1c5)) (.fork (leaf 0x1b21642b819) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be3746d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1762b45588b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ae17c2c857) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac3184b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2644b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1aa1642a845) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee39c63867)) (.fork (leaf 0x10317b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b616c2981b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e634c59873)) (.fork (leaf 0x16625c49883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19631c61883)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1962ac45883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be33c6584f)) (.fork (leaf 0xbe15c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846f8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb0d5a2b2)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1aa15429845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x107163) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x20238460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61742d84b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x11018f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c436851) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb215c2a853)) (.fork (leaf 0x17a2b4558a5) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe15c29817) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1541a815)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ba3346288d)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d42a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba36c668cb)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea35469895)) (.fork (leaf 0xf21a433849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0xba16c2a84d) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba3544e895)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b21642b855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1101a7) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021842e859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021e43b875) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4d62234)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8cc7ae452d9376126a23fceb508fe3ada24bc843092d149e7458e9c8a373bc41168ef28a073df42814509913a28da283c831165514162c483c2848b09147c34503848a3e12280ca41147e2ce227fcae715ba2ce227ecb2910861bfa27dcae710c62c3a27bc79114cd13a6373872889c31dbc10e44db8b1207da122cf81048a3e0a266c9bb13c62682265c62b1376126a25dca7d14d112c63ed87d90431129e3eb87d5043112763c88a668937277c4d044979656215c152449591122b1c50342a385462caa249c7d70d651246122860a891b2cac17282aa890f0aac5954485868a0cfc10b448182e2160c0f94465959a2aca22fc47d08f2086a22ecac515162c1222bc00915322b9c587445195822b7455c444d97a22aea225c701165111264e689d9167110de4b88436887326cc4d58b38886f25d410e44338e0a2ca2214c1210246086a212cb890fe5108e208840f042d0ff620083fd042d108604080fe882710142018216881b13ac27b89a287f70f341e9821a87773e8c7d942f585ea380a1dcc2f51c010ed617a8dfe87630bd46fe43af85ea37ea128c2511a3d0eb61288d1c873b094468d439984a234621c2c2511a2d0a1e1438d1087070a1c6874381850e34321bfc2871a150dc61438d0885170a2c679436b851633c21b2c28b19dd0d7e1458cec86bb0a2c675434f8016338a178c2f119250cee1788c9086730bc4647433785e2323213ec27d18e50a6e14d8c62866b0a6c630429f853e3152138c29f18a50956622825504e230da199c25518650cc6593869a865f2c8c345432d96461a22195caeb060f2284519430593ae2672181c40b042d0c062c082ff864e0efa17ec73f0e822ce217cc2210d7e1aca17bce150652385a17acdf7000237e202fc38900be0e42179c3f508f20c5c23842bf98d6023c636428b99ce089c67442879a0a05cc683427399ea2ddc67b42599a42069469142519a2608ac68a424f99a633446548b711955042e0858cbe8017325c00582cf05e233341278c831926328c00582f104fa33341278ccf196e32e46548cab193e32441798c80849f32fc63c8b6518f5002e17a82f705e232541678c87057e31dc14d8c690516094412c8273050e093c0058fb11f5e2fe2005c00b180d093e1278c14850f0a1c60f427384e630b212cc259187909461288c4c85170a2c62d42f7992e329a17ac2f1059e09f465d8cbd195232ac64b8ca319263214179cc7318d62d74636425584aa308410f8c2284ab095461242f1991208a464542cf84fa0afc63a427d859e0bc413e827104aa311c6248c41186a30dc6188c250306308a178c29f18ad0b3e14d8c64857f0afc14f828b18b10afe14d8c66853f313c0018c50853731741108c5e8517094413e8c4a84a309641288c3a84b309cc12c8c2a84e70a1c1398c1c850f0a1c1458faf1f5a2fda145c00b18090a1e1278c1284fb09441388c3884a309641288c2884b309cc12c8c1a84e709cc13e8fad1f562fd213ec00b180509ce1278c1084e3094412a8c2684a309641288c1884b309641388fab1f522fca138c00b180109661278c0e84ab094460b825504b23e9c7d28bee84b3002c5fe4255849e302a128c25104aa3ea47d38bf084ab002c5ff4251981a093e5928c0880172c845fd400980122ed4005424980122ecc005424580122ec4005423380122ebc005422d80122ea4005400780122e3c0054005800a2d24003422b800a2d1c0034229800a2d140034003800a2d0c003400180022d04001422780022cfc001422180022cf4001421f80022cec001421d964e2c8c59a421b964a2c84599421996462c9c598421796422c9459741ef9612002a0f6cafb001507964f8800a83c327bc00541d193da002a0e7c787000d072e3c2800683931e0c00341c58f02001a0e1c6df000d07063568002837b1aa400341b98d4e001a0dbc6a5000d06d63518006835319ac00141858cce000a0c1c665000506060038663000905fe0038661000905f6003865f000905ee003865d000905e6003865b000905de0038659000905d600186570001058e00186550001054e001865100010546001864d0001053e3238008829b1904004414b8c7200220a4c6350011051e3048008828b181400441438c06002209cc59b001104de2838008826b0cec002413386720012096c3350009049e1998004824b0cc4002411d865e001208cc32d0009045e195800482270c1c000410d860a0002083c30300010416180800082070bfc00040fb85fa000207cc2f5001103de179800881eb061400240f383060012078c181000903960bf8004817305f400240b782f6001205ac179000902ce0bb8004816305d400240af82a20002056c14f000102ae05c8004815302d400240a781660012046c0b1000901e6057800480eb02b4002407381560012038c0a9000901be053800480d701d4000406980e60002033c07100010196035800480c701a4002406180ce001202fc06500090176031800480b7017c002405980ba0012025c05b000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x19ac7a646858a663d8232fc65f1eaa19ac7a5465f8a663d7a1dcc3b90cda3bba1dcc51b1df50ed61da866d1dd90ed628d8ef887630ec43368ee88763146c77a439d873a0ec417b8e20876319bc717439d9c6638f21ccc399073a0bdc70f439d8cde38b21ccce331c750e061c0839905ee38721ccc66f1c550e067198e3886ff0dfc1c082f71c350e063378e2886ff38cc71b42f585ea0dfc35a8de686ff19dc6fa435f87720d7c35a8de486bf19dc6f94337876a0cdc35a8de2866f19dc6f8433587620cd435a8de0866b19dc6f7433386660e7414f8cfd07010cce12c8d28857f0afc1cc837f06be33ea15fc2591a4d09c619b865f057e0cd413883330d1106ce342803f165106c60d881b301e617ea3b4c221013a01da0aac227033e05ac0aa47678002227443a476584922c123b1c22100fe01da32bc0010cad1d8611080bd013a01da3afc82b165518c6133815d0c62182a32ac21f0ca91d7611080a100ed17d611080768b9b05942fa45cb947e29042e685ca8eb7088404083f900ed1d66113819d02da0552004c009161d1ace11086b289f7002427d475796560adc155465d819e088404f83f90cb90be63e382f88eab11cc5b1846c8ea72ca437f8bbf08650a9e595854517020a9a3a8c1d716ea07623a7c82f165502ee11480ba8e9b001c435474b800221d2119c23315351d2600288ae8c7f092431f46fd8dfa2ca23a0c6ff16511cfe4188b2a8e7720b4595445793ba115a184c0010611142e1138154845b08b4285472f844201da07ec0fd165103fe07f8b28820304045944725843e00b219ec0050679061e11581868b4b08cc2d2406d800601b238fc2270ec50bee00382fa8e3b0924582471980122c3a389c2a716550aa61548b2a8e230aac595470f84421aca385c82f165519264158b2a86cb00243244339950e2b2c503429f86ca0ce466d8cdd19a63344127829f0672336c668873919a50a7e5948129197e330c6578c97053d0ce619c870b0e1e0ce464b829f1962326419b865f057e0cd41388689066630bc5a78c308e1f0ce46558caf192e0a7a385cca9195e325c14f470988de117c23d84770422084c59b4707936a267a382c35506b6085a381caed0fa62ac2380c0d501a2085a37dc19f02d607ca27ecb290d0613f237bc165040207f2379c0090c421922031c3bf07860c64031821a8d131a2462146698cd23dda378c6691ee90ce619c8cc8857f0afc637465f8cbe31f2376ca8d14cd1bae05182eb04ad1b9606c86d08dc708ec5678aba8dc33d4454a8f528dbf399c1ea8e688da30884200865c8d97367c4038da08d933ad44bb8eb68d8326ec4cf46b98712049c1c546b59bba0b8c6ed46b19b5a36bc6cf8da11b262e2c6c546af9cce242473446ad965203fc5b480fc8d570e445a6838c8d5329dc53246a788be1a961f984bf08891a8e06b862905591a865628ac116711a6e21c89a28d1b17e412b468b9656066415a82a88ce316240c7856287c31e343ca8218869f2bfc34642e390ca0b8c59542cf83321512145c15f0b890a1e3cb8799043109f610f867084e711ec23b8b3684a3399c1f08e68801709cc3458251050e0a6c681828b0016325c13e8c9f069e093c659400b869e093c1678cb71996002c672468b84b234b2139cd3f1a7a1a2c1398d2e8d170a6c67f8383075a0dae12c8d2a85370dac345833919960a6c1678cb88d17338419c8cc7197e337c6698b7319a10ce614d8cb5192e0a7e12a8c9a8537095413e8ca084ab0ce4345869b05360a7c34482548d370afc638468b8cbe31fa344cc4100ae30fa33bcde9000e37aa337ce23000a3892336cee509e23b9a335cf470aea3d22334cf7315963dc219dcf9304923e52178cf9b00123e72167c27d194a0bc432f82cf190509f619d8669057e09f2334c65f19010966690825916561e6c691466784d2022411d466582ce08040fd4663840a01240fb4661894e2ac232fcc79014a31ea32ec08300ed196e1fa830f088919660f980b303ed195e18f83550611009e01380dc8cab19e4338465382e602943fd825687e3282c5ec8a0c87cf0fc41f3821a8ca3097c12b809b043609d41378b368c9f00ec1f8838a8c9b17e4322864b8bd2191e04d821a8c8b05a42fa4303880e0c0a321caeb15611906234811d08dd18f60cc856d03ad18ee0d287931655070e39381c30c731ccc10e4637958e2aea31ac5650ad22cda319c703165118c65af823c8c5f063c316c15d0402076a305c26702ba08fa304c429043600e408446078bbe09ac11d4605818a032410b46038a32145c10b46018ace15ac59b45ff89e20f220e1c72703861c8a2fdc3fb071517d6133825e8bd3095c12e80b50bbb09a410d45cf811603fa2e6c74f0ea22ce22e5ca45148228fc521821d0e921d2c59c45c99e4e291c79445c794ea29922e2c23916b208f22decb2b05ca16de0c582aa8b67273c4ee8b388b5b17cc2e845a78f761ee459c45a38a0a162426d83bf03e604642d0c0b30435167e7bc85fd1ef516766bb87df0fe22aca2cdcb2b10be1f4c4184599908620b22c6cb7903f112ee54984ba8b17225c51b8a4914962ce22becd591ad515ee6cf826d1b41156e39a873709fd15564ef89a88a972eec39644938d6a124a2a2c2a51655150e0fe8b7b03ed14fe51a8bdb147114ee2c783c48a731c2421945339eb6) (ReplayFast.packedGroup 6 0x2ca24b5c21d0d2a070a4b2c7310da61ca24b1c02f008a1c924b0c5830ac51ace36b86b292bf2cac0d182e50545257653c876492b7014c2c78171034207ca190c3210611256601a872487b70f6c10d493796560b7449b400995d2002210acd53042a35524abcd410d110afe74a82559d523af2127c255049e0afa4aac08710c9254e09e82fa86df0db41b781d4929f39c44a5ce471cb508266a982091aa9123e75a848f1d6d25267858f1a928f0dac1d649459aee35fa4a1c32908e5002654b8008928321f43a5480586b20d4c10b41418ffe201209dccd319a204ec0a0821a927f1c7c10c4805900a2ce249ece9912773ab476049399c0a0c4c703493783460a8a49ac053111d0c8e191830892671db410c493187c22992497cf1f1e6124b6405879b048a1e7c1b58503075916f659582bb0b7924ae1738b36925335fc6c941cb940e072c507492796560a8c5bf8712924b1a043998632924729d446349218e621b54394491f8db21c3a159cb2b05660b5c388491d8dd6246c0b98a32923717e40b886ea92332ca439886c30895231e45c88c6922f23a42344915818e032c10b4913935e26f42804911951e29b4534488391061d9a487c56d121b00f41c4490984b62de412e4907914a07ea482ca8f11ff29bc5344101965200dc0a0810083db07b459c48f58d7221940eb48f38c922f2c39f48f18cf609f2477c2cb056a1cfa476c26702ca22b2475cb290b9622e433f875291d302940518722912321ec448874a91cb139c06184b891c70b7415648df8f1e1e2c10c48db8cfa09f246cc0310b9d235e468821691ab0b8c052872291a7056c0b6850a90f32ca406388789063102c063883091a3056c0c4850a919f09a4466c09b04b5232e59486c50e62112a464cb29136a1b1439888430895231e5078a0d110a1dc410e48c590fe1d2a461c83b11831e4441948bf819a212245ec5f30bfa2ac2108c20b0422117a45dc155042d22e65218a45043922de5648ab2916b229424048b385c60b7439f48b1840a00ec3a848af96be110a456c25f16ce09822c6c58d03ed22ae2ed8acb156522a63c88a7714d5205e1a580cb102d229e44087668b9f2ca416385ce914b0b6c1768b369147216c41b874e91370c3c184488f8062032c0c68724911b0c94184488b8bb6020c21e487996520b1c03f80fe90eb0b8c16e864890e7216c41a873e90e30804102845e90df062c0c8864885a70aec169873e90db05ac285486b8a2a144c10b486983a62df40ea48658402081410d485781ae139c25c485191c22394503484985ba0aec0c582ac90630284417c07f0be920b616582b50b351aa63c886a890370b1c0ad81d490332b1c55948178066069c392481591361d2a409c15b046d117623f8ec0849326e4124885108b9197e795865e901f3c2478e47af9e123c621d8ceff1dba0ec23c9ceb91d951e267488eaa8f0f3a4475247859cda3a0a3c1c2f71cad1e067218e568cef390c72e466f8cee19ba3bfcda51b751df66d28dc08eef0dc46c747759af6363a367cd7b1b29096612c8d6a805b00b46a546b59a66352a34fc02d1a891a266998d448cd719a43c98eba8cd30ebc3c48ea6875f0ebc3c38e92875f0dfc3c28e8486ff0cd43c18e6e866b0bdc35a8e5885ef0bdc19a837f075e383217bc2f71c890cd62cb83350f02374a2cbc51f0efe36f228fc3850efa369a1c2c3710eee36421b8c3710eea35f21b8c2590d1235b212cc051070a356a028c02d06e2351a016c35d04b234d2007c00f001a087c0288485005901de11080c5010201da249c2210d9e124a27ccb010d3d038627c80e08777165c28f425584aa1eba15fc25519860afc3358cd886bb09541ae83bb198914ce29986688f3b1e7433447ab8a661eaa405c79d0f5520267928f36900f3c8c79b48039e4a3cd2400cf231e691ff67828f148ff73c1478947f99daa0ee23faceb31d8d1fc67588ec68fdf3acc76247ed9d623b123f4ce8b1d3d1f9e7318e788fcb399473c47e39cc639ea3f0ce651cf51f7e1ce8e4e85eb371c17a47dd9b920bd23ddcd9d1b611ee66cd8db08f6736746d947b19ae6361a005c00b1ac91ebe661835c84ab1ebc12a8c9c8f5f326465842f19f160bc21d6cf8905e10e0e7c58f8e86d73e247c7429b8536353a199c29b1a99002e14d800b1aa10a7e1998d3685371ebc1b583ad07060a7c14d8d008f5f0ccc69d47ad866634e2178cf8d05e109167bf82448cd33dbc33447ab9eda19a2378cf6b0de11e7e7b486f08a673d14299479d9e8614ca342cf410d091e6e79f86848cbf3cf432f466d9e76197a1dccee307710ed677083b48a373b7c28d866d1dd5146e28d8ef68f273a8c3c4ce8f0f0f3a043c2ce6b0f07395435ac2f71c810e76709839c873338441cc43819c1e0e02337ce0b06fd0bde1d786b50cde382417b8e188cdf19bc71346b59c6638d217acdd905e90d7e6eb835e866f375419b46779ba20cd21d7c781075e19dc6e786b51bbd19de33b8dec8f0336e43bfcda30efb36343bbcd790eeb35a4344cd57070b350c1b8c2591a610d7666b82be84b319ac12c838506e233e466a835c84b30964692466b99820eee64c8cac84e330c4138433b985e09c2178c3bb05e20cec7cc42f185e23e821ddc3bb0cd60cec7cb466b85e23e7a299c5331eb219ac7a745338a663d8a342c6851eae))) (q (q (ReplayFast.packedGroup 6 0x2fbe2b9863e97db2b1c55d4beb81b6085a5f4c8b90ee228225f3c76d0e3d2f9616e816b04c12f8e521889914692f8644f8b9897bf27d41c8432b95260caa56ccad90e392f6615b823a97a713ac25c4bcb81b21cba4b9c0cf01a6085a1f7c7f90ff502fe05f818d12e50fae1f583ef166d2f164da89a2978301bc039823a977f27d42ff4bbd952622a25dacebd17672a2c766851a9763210c5d04baf804200642ee809712112eae05380ab047501e603c80a904752ea6594844b176e18ca501c85f10651f3e3e887cf043125464a68951140d260e7838f0b1e42202440582451306140c3cf8a030f352e9e4ef899c95ab2b5438e4ba396560b2c5d0c70b17a61cea1f7ce6707de39a25cec87b0e952e66440874a87d739a41f58e66972b399c5ce8e688f271e4c1d84b9396561c2c39d82e317a6097259dc1a316752e463cb8a62971f277c5c6c9b513512e260ee8b5103b52e0e57f8b28825304a464b824f197e28ac0608ca906b904a65948cab192e04a2183ca93060d2e060c98197042d2dfe099821a96f708dc046823c96ef364c6d44b73965232ac09445dd84ce17725b8cb29007a0b1c07e4b698bb6174246ccb2909862ca406588d88807100c190c30f067e0c825b2cac914392d8e59584b10c910c061a1830096c30aa45b582a296bb276c4ce4b5b878a2e4c1e14b5995d618da5aac2df04d6179c051825c96a70c3c1c94b4f842e18143924b4d936a267a5a4c15b03bd2d1e15d81d6968b0e345c8838a9687027c39740bd817a02fc10b4b4189a6268a59fca891e1d2cf60518b24967716240f94a83907e2a0c38e4b3581162cb2599c31104352cc65c88440965f18e43954b2d89a626c42204aef8fa62bbc55e4b278b7e056c0aa4b2588de2e4c2364b23888a2d6c21f4b2182d6095a4a1c89f12852c7e02a8504963b134c4cf4b1b814611ba57ecafd163301342c483c300ca136a58bcac716212c562b68b0a96271f245668abc962328245e28a0e961f1f4c5768abc961b262445c80030912086a585c03d03a917ee1a185fa9613227c3a54b0795922af2161cb29027a0b0c07e4b0584be2d8412d4b0383f22d4c0fd4b0182b60b1c11b4aff9376267a57ec0550b452bee268890e95f329f4535497792ee086257bcaeb15792ba60af81d8908320ec42081d695cb141c17181f695c711042228083061e085a570c08908812b4e320821a95a300f42b88388959f2bb455848af89de028c234465b87ea0c3c457865a8c731cc431c4ac183aa02e40eb4ab795da2aea55ac72717821caa557c9bb13412aae11b80e504752aa61888390864b0fd4192889a826b04d410d475b81421d6a552caed156104a6127835d025232fa551c78f0d2e236a54ec38717320e3a54dc43b173e10f254bc5db0879271e4ef899c9383059c10081f8930f08ac10e492d9382271c59c429f867635046978209053e35246ae46e18dc224b23cec6e10f391fe64c387f887633bf44c383b08cbf1b8432f466d8dc219b228dc9870a351eb619d87ac8cdf24e433742f7867624e413882f71cb90e0649c83808a3f0cec138851f1b810e6649c83988fbf24e43ef433386760cca54ac33b053d00b6138833b00590a6e19d829a875f09c449c833b075e3a9219ac33b127209c419a478384e20cec49c87828eef0cec1388776870b0cec13883848cd309c449c833b0cd10dfe138833b12720dfc741469f84e20cec34f4597867609c42cb4a8f84e20cec28f8dba84b30cec138825880a30cec138805086bb0cec138835c849f0cec138824e86e30cec13883711b291ec600587b090171b8440545338dc214ca3d5c6e10f551a1637086848f371b843cd47fd9dfa1ff23fdcefd0ff50ed64c383b48773261c76b83b895173bf47804a899dfa3c0a53dc9c70e3905be0b7850a94e32cac16f875680bb075402e81da834306740d0821694c32cac1548b6f090d29760d581ad042d296e3e48b2b05ba27345b782a894af15ec6d64a5594da29cc59c4a51843a22e444b8a3694970aec0cc81d4928322744a0448b9652131c01980fe8907120c2458b3694930f4c01c838e94630d1c1a68216945b1f4c5778ab0854f2cac15b82a69457334c39c8cd0857f3a3423f82be944f22e429f4a2396561f4c595859b10be2f2c4154a1d9172283250cc62b1345262e4c58218942f2cac0d18a0585ba0aa2501c5c91e6127fe443821c93f72cac16f80c10e2527e6138833b1a8209624fac3cf07a22cda4f9c9d7135127c61fd831b079127be4d8899e8ceb1a4433a827c93db0214134823e93c72ca401e84d10b9d276616e89d382e207ea4e6c7c913970b7424349c98dbe39d24dfc6df1ce126de122879f0a06260a4d2ca93146622744cdc28714c5266627183f308d1265e27889df077d26562c48595132729d45344991842e056c11f498d865217fa4c5cac71102281a005c33b0412002a19dccf502be33da138c33b008209c24c3cedb09a63b624c1cf9105e11b5e36b870e808f011c01787249303134c261899e8b7b2cac06085bc8a770c9c29d497f814a1b74236497d95da2af24bdc4f113b611ca2c8c5910b0629a24bcc31d08f21d5243bc877112a1d2a094ccd3025233424bbc87f140d25d6066899e92e700c439249718e5206dc391492596521ccc340892512df2ef43a0496d8e6a1cdc59c4925924a) (ReplayFast.packedGroup 6 0x134c66544bd897a2f7a67cc2170e0233de01a800e99eb134c1c44c75806a31d2487c9e7124225aa1bfc4c7121d0cd66b38e7f192e0cd43c286b106fd26de2cf87ab136d23560ae8b8901e608f2322cacb01162a6a0b4c16904ce191446a825a941300f407e475982be2822287c08b18c10c9628780c50eb21814242832499cf29dc3c88a64921b15d40eb475982b61d62287c0c9018a0a4414e886b0a1e339c06480c510d6044c082890d0fb62acc40c8acb0116134421e490d820a0434000850f050e337c532857509a22432673c605015a022c6308b0b19ce2992585c57514ee2c2a679c9df134133c66b38c970d3e08242be4cef8156338a676c9d1106d1df63be833699d715d45324ce995922fda673c829156533965cb838699c713c44ed846a99c329dc5334cdf94ea299266ec0e511592e5642f87bd118513b627683648a2305c4456450f8a22143c30240f581ea03c40ee46b1972a394a108cd990d610836108820d04e52ee62258bb90865295e6c58d9714ad1ba639386e904f9323675e8c8c99b700ec1e98b4499b300ec2fd4cd78c522aea66acb3f1e3d333e5218a0e998f18c46634ccd8efe19ba03bc0a107f201da493cb2b05be25cc4934ccb80821bf2664c7870f25331e2ee821b011208fa662ca431621330e2388b6708e5330622f83f7088d23362f988cc997b1f2459580cd03160aec4e64cbb9aee15ec6bf8b7699730b1c4f64cb785ba2caa658c4ef00aa32c265ac2190e9532ce2f986ea996316241a183be995f17744564cad8b120d5c1df4ca7992e32fc515805096e71774130435d992e0d745b94c5f9b02364c62f4c5181463142652ca8b1cbd328e0478236994302842344c9f94ea283a64ec7c50f8e0862140c3fb050227d21aeca2b06b9326e5f484e318d1238e0d188e297bb28dc5ee8a38983b057c50342cf96560ad41678b2a930f04bc1f4822c897b12f460e4985891226144c343e79cce0f9c7344c99866e36a46df4c958b821512649c3f5042d3246079821a991f0fdc6444c8d97663c2a5cfc469173e11aa155cb2b056a0aaa642cc851561322e15f8bb29913117c4bc846f0132086a643c43d014e111219bcc43066d19be621866e86bf310c1af47dd98861f7217acc4305e90cd662183348f07310c3c1437f98860dfa642cbd11575320e55f896c990326ec4d44c7f8ee218e263ecacb157511b62fc809b08d9261e4c3821a862f0fd418b830898f7134c24d4c79952629a2059c0b30162076a63bcb2b05ba0a8a63ac0d5009e1c924aac44508820c444aa4c738ba6175c6174c718bae18fa637cb2b0c4e2daa636c06900d611a2635c0b5043501d6239807508d131a625f83f30971319e15a88e2949700f45254c65907a20ca631c6c91d4125166d686b10d962512630cacb159208da5b5cb2b142e2dac49b4c5f8af636a21edc5d90c7d09467338e6904a20f6a62ecac715ed316e0af8494906f20dc4228b3898b3134c4d8890e98af02140844c5585be097405a825698a72ea43a0808f05962aaa628c2df04ad313e15a8b7a989b09ac1328b36989726c44cf4c4984ce05a45824c478b1e01541df471f8ef61c7a622c7c312f9151e2ca854714cd306645682670c952ede5948c19176e232a621cdcd0596372a14dc29b1a823522620c041071a15d42b68a64987f2b2c5638440987b0c642398133078d1cf639e8743043916ae56585ab157130ee288816e9873022c1638236986f130c58e4c358dba25c208ec117023a110a596c9b109a62cb4096843c88432ca410b891508411ab659484d1007a1ab2619ca0917ae2832618c05509d60efa617c20704062cda616c4b1157930ae35e870e9853086c2ee8089178301e45d58bc101752f365348bcd14c5309e69786b504123572152cb2b019a0aec1528b2a95e72bcc38c4c2595da1f0c5648abc90fb21f43a548c190be2302611c23d16f603cc1fd4c2180aa07ca60fc08b046d19560a986548d331a6434b83be983b131459b4c1b80ae196260ccb290d8a1cc431949ff958e22e450e8b170ede27fa60bc50f0a222fa260ac23d16be08fa109c45f181d0836106821308bd304e4ed899c8cab0f8432a4c11856a18ba607c44316be1112180c4f106012e2e595854516da0aa2498cac713951eee53b89308f671eec3d98d9f1b42365c5c58d8a981b2b245034bd5856e0ab20f6c1ef03d92a26008801706060c7c271846893972acc5ea8aba922f2cac0d189ca920f033439d47fd88f611dc43889068ff717cc48b47f98ff21ff21dcc3b90ff90e061dc87fa866f0cdc1c043338666358214dc29b1ac51ff654487fc8a372a24788439d8a363ae47674399873224e41ce8e5097d70e647264a8b8732392a28dc51b15150ed676983b497d303645f545a39632168a5cec17917d1225644a8b9c981718ac15b80cd0346238a284c89d0a122f2451d4c0989c613c45ff4b8381b603245c14c0790b61cd439348bf8c5222fa439c873165530163e386bf0e1d234e0c488d29147228c5954c03958e2aca2fac3f90142020c2fa40bf809e02fa201c51308052d861a4850f064927965b08b2a8013279400448f391e62caa600c7c70d9a1adc38746b58f5a1ad25ffc9b513452ff628085cb1096112a5fdcaeb15752fe62878511042d2fde3e48ab297eb180c1844bf39da20ed25f8c0530e49)) (q (ReplayFast.packedGroup 6 0x35c26cece5b1a61366e2bd8da89b2b26c44cf454587e609cc23945139656145428985449b2300dc0ee4d8f85ba0aaa16cc2d9090d36366e1835e911b036c181888c9b133c9c5238f289893134c1ca460f8f7a20f439f43db8c1e13141ed4169989205a26c3c07516ff01945bf4d5d9aba33ea1cac395071135f62ba8a66911b03645f48a31111935ee1e68aa89af317542e84d7588be11ca6b9c15b02dd32865f98ebd167e2ecc2cf454597d21512208c41119411b5e04d82628d7f1afc36b4d319ce233fa58ecacd0f9a2aca021c0430b2a264a021c043007a1654534857509a22c741cac395070d0bf617e88b8963b34c458e838887c70f8c6264d718d1215f23e0c07301562c9236bc7c10dad29c659580c114e10cf61e6833c9adf0b2c11f4d6d82d61baa5bac7d30c9108e611c8b75047535ae2ba83f09ad32fa46b3c15b0c8d35962be8d809ac7026c4844d61921219042ee4d5b997e28ac1b84d598afa1dd26abc3f31aa3117c1d04d4f8ab61d4a6a6cf1b0a063cb433686f0930b3ad475b848f130934063698d009a9719b469fc6f10a05327e52a8a669313392472d49859312261262acbb31c8e3af472d8ea917ef39c467f8e94937f017410d49b795122fa2497c9bf19fd1e7e27f8abc8def222464f40439652010c38346e3806a1d42323c2b503162e2225ec8b104ca09ac0978573166d12de18c83cd078d12a67548bb4874311cc23783190c8d0e5e6df833683e3086c1fd833c80f701ec397413588e601d409a414d80760f4c1c641458146315209ccca9165232fc515877680bf3ab43fa845d07de2fcc4008b3f1e3e3cc43cd89b6808716544c984b70086053425684a1095212cc02f860f027216540c88a6282732d4409c814d072e0e840a2405f8b2a2fdc3818d3f07220e2402f8041125e04e459489b5072e0e841e685dd03e20b2c1608b7505921bf425e808f0bce1e7c11c41f18c5a07c410d85fd16ce11c405380ab0dc505161e683cf0be6313403a886507f605940ae86f7030e0514452492f8b2a064453144b780862cac15a84b703160b7424340438086352c2ca892f0b2a0644531492f9a7e0d045ab87031652138c2ca88b1103218dc68487db14c629a43cc881d050e29b45398d0517320ca41e383cd0bba242404d88650ea2156c4974d4b96560ad40c582dd14c134fe2ba8a68925f01043a940438b2a010c4c941e9863e0c220a2c5e3028a11ca021c1e9008624bc2ca8d4b008634fa6a5cd4b0aea29a26a5c5f306822d5c2c9857f1652102427188b103e218b4100816502ba23b413382cb05820b2417181870e161cfc25e81450f3211cc2588329173107c66a581f1119e086c5c78c3c9a97192c5c78c3c897b0d0425e494f80ea0fea1edc2c907b507a60218b29125e26545c78b571a7e0d0420484e30be6319c16e8c3d094623b4325803b07a60e3a0a7c94f19fd010e4978b2b056a29842a2814f096a128c02181e9132a0ad420484e3171205740ad8be9063e0c245a883fb00ea16a42f18bef13e92d461c88b51071d24be2ca819114c5165e2cb866e8dc3200459f892f0dc1341668288189a3f0ad468f4d479526264a5f3ce971d5211fc75e42c5858a075a3bdc77b17cd351610c869704f9257641f895c95f31e4457c4d4389f21a3a32bc657042d31165668c449a7f2b1c5874d3d8812131c06684b89a770b3426b83da9a7326c44d44d3784321e1636c8c048f071e0c36f87849a6b1e043c24d33819a2e9a698c4c707112fde5668bf681df03bc07683889a5b279c36e87289a5723b43254d298cfe1ccc3a94d278812131c47248c18fa62302690cd111a41348e2938d229a4b0b5c15782a88fa318e43a946db8fa21b6a691c7ed07dd2e8e15a8ba29a272f246894d219a2625aa615c6410bd1253e7298e3f0dbe253a36dc6db1855347e17286a29a3b0de43a848159102205268dc8811029346634289b69a2f1af436c870e9a2b123c10d84899d6a122475b49e994ea29aa4dfce531c92396c4df471993d21c62689c17b02fe310a4b5c96512d516ce2d989a89a2305e40be8c428d671af43594d0f82b6085a686c887199d342e440889d0e9534262fe85f30c6d341e62688ac9a0b12c444e8b989877056c61d4d038596210c46a4d0182fe05f431c872d1776259267acbc30e59325e4ed89a8988722e451d853f112e1de410e498382b6142a225c75300822ee467a844a8f3f050c23940438f3e2caa017c02f008524e63c187848f3f0ac416b82a88cd711fc3c946578846195a1d8c79f0a050cee4ed8bfe84e339fc64b8d6718860ec449c8271067619ac765459f8b3e260a4fccd67192e27e2370c59f0dc11e1673f878485ef359c64b8c4305ed147e64b8d670a3d1fa673f87e88a4f39fc293402d992e00b21d7ce7f192e359c62183ae8f07325c6b387828eef325c6b38776870b325c6b383848cd339fc6b38c97188619a234fcc970d3d165e64b8d670b2d2a3e64b8d67151d096664b8d6704b1014664b8050849f325c127457d9ace15f21b8cd67192e0dc23d8cd670f61002e6b3800b1ae63622122c59f0489140e2cf850299ff39fc7434cfd9ace35c267dcd671add2f2e73f8e88812b025403d8bca8f6b01043da81d497bf0a1c53546878d0e2f7c1c8468793861a1c37e454b8a961ca2665c8a11475010e021872497bf) (ReplayFast.packedGroup 6 0x189c4518e30800f0c4c5638a77141e38b42c48e2706860c4c53b8ac7140e057c0aa8a0f138e1e442f985ad0baa17643b2800711460b740d18bd50c0a267427680fb177d38c61898765162d38be02683d316b51d9651f8a4114ee2b1c4ce89d113c2140441b84390ec938b659488431192312445c4e279c4e2ca442188c9189229dc4ff4e2b833e085a714ca850e39389e26383570c4a389c08285c30a32245427184b89c4f10241898ac714ee281c0af84c706ae18940aa8e27061e2452713c4e30971205e02988169c4b138c25c4e238f9220ec39d4bdf94ea2f7a710c83d0e7536a66d4835e9c3f1dd41ae8da29c3b15d45344e1b8402361a5dcc35d177232aa5e4ca3b179228da6e2ca8b1b8924f672f893c8ef70a1c3bd82189c332084531468196521a0439987409c2f0a1c5314e158c0a2f526e3cdc70ef9384e3e98aed1571384673a87e89c1f333436583e28cd70ebc335414d8b120532357c6af1c7d38361008b889c172224473435386a607a2528c34514a11a1e7838c9b1d5a1fc41f786868a272cac31482b50a25367672986df1b39382603d821685e32cac15a8b8a848b09141784dbf907a20ca167c5190a2e0b3a19bc77d1b7e0cda0a4c03d02910b3e5958be9059d381e75e83b49bab03046ea4a7f94fe28fc5074def96560b746f740c381862f4a152cb2b03320a92702cbeb1cbd380e01b8750927b39d449e4e019d7e0ed26ffc2d118e137f630186569bf7231410c4df58e022f4a6f1c3811be930ee5638b0e832b065461d4ddf8bb60fdc2d64d299936377a58dc5f316352db65958199059e2db46f14d138b1234a2688c5f31ad9332e4408b0886ff0d2c1bf427b95da09ec42f8d1112d50eb65758cca86d70dac1d6427b9a2609ea6fcc2eb0146139c6154df7806a180a6fac3b50dc110462f984109b8725cc6e14ded93b637b239eccd30e7a33426f5c34117a5375615d818b1b85373612786889b8b397c6ddce751935027604e872e940b2cac0c58a0489af176426b8bee9b3700f426380fe9abf176c045823a98cb1ef46324d298b1e053268fc18b1bc5345e0c58d1e99fb3c3478d8f330f3614cc12282f11a7e19b47978f070f5d33ee1fb827308dd00be017821680bf328402f4b159aee35fc3678d9a84630b1c1188b1499ef3abc76043e39aee0e142bd8ccc850331341f483e284ff0a0413f89f49797025c2f44815902a0a1a4aac1931ae51a1e74a8686918313444aa47dd908623021ccc7dd07310bd617a83988fbf1f743ef438385ea1f7a122c24507050dae122836a8fd32f2c3f44ca197963a6a64dcbcb1d310cce1998cfc85370a6c67e435f9b8a0d7a63acd5f19f531061a08c9a830b0614620482b90562caa307c60f165531266948b2895f32a4c57c47b58aea1ed232ac1510ca92e760be8b9c8603277c1804be188fa17e41f984e301360c9c23a4ad990a62b625dccdd516550f6e2b983da8eff2ee45944317861a0c5a2a3c5750a8d0cc602b8330832f065c67b416f9b9a05ba337c77f0cdd2b562ed8c38862b334c6688dbb027505360a6859513250c2618a8308951f0b2c15d873a829b010c0a68aeb0c6d27161a68c748ed3020c3b448cd8312206a03dc09100f520764e28ad4872b062c633418d831a062410b438d951e19ba0a6c14d007a0e3426383950aea165453446879d823aa4650438d829a00f41c6444b82ba074a21bcbe1050d0e362ca8c48829b164c2bf86870b2a37ac534857500862f84531828716521b6c35e83db0682053468b881d071a112c1ea83e30e661cc445c843717ba08ac0b988cd07f531d60c68c74871b0e345944dd1811202ea68ec8471072140256cc9c515b11a1e021833b16510dde1bb8d1c871b1a1c1c64b4b9b521df228fcdd118bd0f8e1f185dc886f10dc45c8b4b04390cde28f83369be729d44448a069be3276c4d14deb9bd62cac0c582dd1bdf2cac15a8a609bdb1b7457a89650e5225c445c8bdd14761de444c86389bd7010c4ed899c9bd318c42ed8c289bcf17cc6954de593ae26726f1cb2b056a0aa26f0c9db1a7133d631c8cf50385377e3f68ead07de3b045f986e19e2e3c1c2e486e09bbb15f4367477f8eee15ec3bf4bfd97fa2ca26edc9db135137664da8c968a072cfc7858f1f1e363cc4796879b0a0525a619f81e892cf25a44b38a32969722644438748927b2f2c49e8bf284ab09541da41d983b62d2c0ec429f853e33ea613cc2719f533fe7398cfe9baf29d45344dd590be183a69ec6291a79374e5cc82869ba336fc6d44149898e0e4a0a1c14902862cda6e7cd4104120cd26c3cd8708e529ee53c885314f528c65188958929f0c9c4a74d4d87f62d424bfc75508e625fc2788722928f334c0988cd08de309147858d4d128d140e299866d048a1bc41c1850305e137360af8a0c9b97136459b4cf781a633da6e4c85b0e7d371e6d187749b870b94156412382463706102806c9b7f1b2c6c547bf8f7e19ba5a1c081168536f656d81dc9b77001439e41dd83ba057c5034db99486225c51d4c4994d2267c2ba8c4894a300d41c6427b830205ec0bf8a5084ef367c6d0827b04ee0fea6d9c89d050d20ae42f882a858b080c1624db18a363c7a69ec4e3068234f23dfcd590efd1dee3df877a9b5f38fc72986df1a69369e34a8ab49b4b350410483849b4734bc6b8cd410412)))) (q (q (ReplayFast.packedGroup 6 0x77219bc385066d0e366c5838c90fb0f7c2d24837913a231240ec7bd10dd205e0068413042b020c397420f9aa6355410a820e8fa3059437547a78fa62b3a3c7c7d315611e2e3e482388ecb0fcc4cf46ad9376376a346caeb156119f622f8b228ca30f8453545d5840a01342c6457d8c2e188c59b455b96560adc4fd44b99652022c16386ac892b0d743d68d491aba1a242be8b151aee0e142bd877c800f0d0c003440791da16b43b2435382e21a32142c16b0ca10a0e3e0825c83670f0c08c83be81ef03dc0f940f190861cea077c2e30509001e0778b4d01de210c14580f1158e001c2c48ab31576272c3ed85fd06a6101c71b88ed05060c643258e2f07a6250425c81b2850703c456389cb156603bc421828b15761f6c1a984071c6e23b427180070b1212541418005079a06ca25cc8871989101e56e8ae710861e3c3c58a810f4e353a0d9c407036612fc54e440790861d4c3e8855b1502293a1a9c0f1158e2acc3ed8abb01de0d4c71b88df11022c5c50d874a86a703c456389cb157617f42c488ed06a60c6418f864b1c72013437d435381e22b1c4e584c709c62acc3ed87d90b12125420382839c860d4a0f4c4b1156503be0788b2903d203bc4988e2d13de001c2c48e2f05060d4c1e685490d550d4e2ee821b013638f2141c8ed05c60b742ea40ef83d22ca407880070b12131c4988c0b0c6e11942fe835306320c7c71c80af015a03bc54389b110fa1e3c14140ef9492177460c8e3d05c6118c2ab8b29000e138c25c87910a921d3c0778d6e86a703c459484c71262001c24a8a4901e218dc5738add0bfa138c2c48791177a22a41a98cac880f001c2c483cd080d12560788ac71566138c2c48889150e250424a8b171c5e32b42d6815f148e177471e809b1c5623b40b28e4083d303c42c481e90e0638b4717867d0632177471e809b043623b417182dd0ba919f607881e90b1238b4717863715ba2b9c68487030f22267445484f106a6265a2eac63715ba2b9c3c8899d11521d3c4e88a8d106d0d4e54685ad19d907a60788b29000e162427184c7102e175441881e914920d4c71c88bb02d605641138c031a121f6c467821b07f6101e2d68a9d114e06cc46f867c86a7101c1a941e9950e07a424a84071c9507a654381e88bab1f4c40c45ad879a262a078c0f11652210c62488c9158e29dc27044918a4e1fb2145ca85103903c6145862501e2277c4ce40f18516189461d85891c5e03c41718de7079a0c642ff899c81e31624717828b175a189c30c8625187617cc00388f3133a276c07880531cae067c0b5886d119e05641fd88a3043503c627885891c5e17cc2d68b5b132e12dc1e883cf1a8a379c48488a50136114c2ea83fb09221f2407885c491470c642ff428b977a377c28c85171c1630ec2c48e2f05160b8c6f383cd063217fc4ce428b8b1238bc61d8ddf0a2e146449e88f31cb213c44ed8e55043e014c25b8ac70b6212c42ee87c911020a2c4514e599bbe145c28c8e0b1339395627885190be639543014e5789e217cc32b8e55884602846b04e518bba098a727c56507a21aaa705c4e3081238a22d6c60d0b5909ae2f2826b04b909fe1e683d304fd316e0b2821a83d307a462d88ba9a8b17741ee8c4c97ab063c43281fe90fb222431b8c03162e286c43e84b0949f1dbc52283f0927b068c30282dd17a924ae17688448cfb229c6a242d785ae24aa141c93d0cfa0f54705427f850609fa4c5c319079124f6551893c8f430bac37d478b96522b1c421878b0f42237a3a2ccd30e8a33423d0c98b11021dbc3d08b110fa2293c3a94e4d82e628ca725c15f117539160b98bdc89c322e45068d0d09c103de07b81f88fa32ca442187d088cb1f242324007800e0c4c5638b111576284c4544e43803238aa720c1e7030d13b62fb84ec9c7b1c0c68489089c771f245668ab299db177448480a50136086c47682e305ba1d3c676875c810b1774042821a9c7320c440b8216949f293c4b6420f841e086a71bc2e305ba38c271ac04d078538ce53b8a0692832a8c4a084b09c63210c3a7426f84de27d2716c9df133938ae10d83fb009a0f2a714c915098e12e2713c7c918b938564ed899c834f069c715428582e607ca141c2850506086a131c16504c534ee2ee826291d708246ae46c591fa23dc5e445cb91d6172c3628ba897cf1dbc5228a0a9783045c09383c4810b02145e046758cea08625dfc12d0bb92dde6c68dc492af17ac59b493d91b6015c5ad48a394ee281a17eca3f14820bf2422c5eb09d91d7602b80550e451b863708a8b127917a66bf8b77072d17662b686708b5b15a469d44578d6a255c63a410380461762003c7911c4e001c16e88a31c61001e7138007020a2eb428c8313162e290451f8c3b1c5a0d0c56385b90b6216242e681031c4e001c61d85b906262c5c71683430b86162402680530c06115c278899c88af01fc3ae8069185617a41828bbe8207040c2d688a30f92211421c886308ae1c2c165866707f62d6a5dfc117024e0f22081c1a31c29001e5df8007020617041a183130b12068c2b18575158e2c44503815f02aa0b7470a8e2c977f1e4471388a31c61140e7508be708ba2ecc1da8502908b28fc52089a313a2278428088371c511d96717864a8bb304b41d045ad91461cec3248abd108a218c27f89d10d35001e7138791000e) (q (ReplayFast.packedGroup 6 0x240c13e83d51ccd393e0a9815113372a4c4cd43bd83f60ef40fe4bd195d62fec5e88ab09c632cac15b84869c4705cc59d42a7854e304a6e8cbb308fe3af246ec1c514150a9e4eb89a91142275c46e8dd1165618ac4dd8b29019a0a9a46ecc791526237453181a9120537460a981511d0d2e1604d8dd08ab72cac2ad8b8514e1388639c80ba9c3b0ad41564a998f9220f445944fb953213ea4f5c2eb00aa07fa272c61f09c91aee35d877e89f727ac27d49d38b06274a272c4e506c900963a880250b19255e2f1895692c717cc1d046cd92c6085a35bc6b70d9a1c3a4b0c18f12c1354e15b89ec970f0c9c74d48df82fe05f439e433399c239aa197c3331aa60a6c54a8d2f170e3552196c041065900fe594803f065d195e41e8656903b217c40e4337866e1252245c48b1651096612c88de941300445044d03907a340a1cbc259072d37fe4218e709b97054472c4a8195262a026cdce23165535f61a18e4e81e303c45954c659c622caa5e7ce21165517661a185d889af15b470e44d589aa37fa166c2cd09ad2eb66cd8b28859f2eb41674ba190be3192562c56d1af924d65e78b2a8ec310143b0485597422caa1acc35912690a2e42a828a94f72b1453d45459b96151274fc089087d3a76011801f041d3a6e2fc846a903700f440d49d98316276274cc28717313a4e171885f04ad3a461888479181d3a3e18c8cc29d17278454884fa91ff2a3447f49e9952627a2744cacb1592022c5804e8795262f7a742c45f19851e7e350879e92332464491405b8792016c1df466195da1982741cac9118d3a061398c0e9bc73c1c6f14c839586320a73fc59514cd39f61df81f3020e02bc5f445cb8b962ca273dc3fb1cf131ae6488b1918d5378e750845d057e378a648c1fb1c963242590c2dd164139e61e38b570791138653b84e09ce7176c045843d08822aac09680849a333cb47b28d18854b2cac31582a491b70a1c10c88da9ce30b2c50b4e6f862610f20c3c2670402061a736c08b187210f41898c1c8dab18e410e86d50e5539ae15a8cdb1851195e4218d030cad39a63e48ac91571399e020838a9ccb0c445548133181d0a061408aa89cc70c3c21e4ae186ae2b8272ec04d03ed30c6172866296eb2dd45954ae18b1230c231fc6130c7d12662ef849915c1396614388f09caf15b45a24e55879a0e1c2ba8a6498b716340fd804d18b5392e0fd805903e5390e4ef899c979f1c2c5e7864881df03bc720cb7d03e938f60448e3988fa1102716c7c90c1524562c78055149e311a245c9150916085a705c4f109c62672701cac715652fd65fa82168ec302043b04ddb8ee62b245064d9987f609fc6b7c0890471358e1fa830f0885353e5498bcc99db2b2c2ed8ab899c30ad43184cd9802e004421185f308d11d4e27885ff16ae0f1a3a0c75308661d0404784d308792c9e27884e713412c5e2ed8aaa960f21fc5844925965226ec49240ed89a60e441c989bb01da2ca2581c7c315da2ae2543c6c91d19197e3d7865e8a3f147c58a439791be0e5a4c5c16503f603cc45649438146242243ec311072518363e48b0684c7099c13145a193a22ce21f6c0650b410a06133828087cb086c43280b516050a06134828107ca0fb410d40158b120052081c217010610fa030c089131608e200ac62716561894030856d020600542e085af0b6a18344cf899d09a613c41a1855d0aee17743c58b270106085c10f803509620e24189842d12861d2a306c56d0686063c2ae85d50c1a20b46f4460d8bba379c48482e301362c5c10d45778ada006400d8cd8888b134c22f843f088a0224599455d879a0c642ae89df0bfd15764d084d315510b0e1eb8c4c81fb014c2c640618b5e040c3128aff1652307c0af82c701162aac6af85c10c1a18644f7899d133e30dc2788b35165a10f4055814704360c4c01b89c701fa0b0c025813700c2180459b857710fa018c2ae8a470ea22a1c5054cc588f20c644bd4cc19c06086a60fc2c7183d31663b98c0c97ab08643b346579162086a241c08d1315040e081862513390b1643888c083df05945ea410393b607bc32b85c10b6a183430c86270b120d0c01e856d09e2063c59589df18b2040c71782cb1076210456082c510ca081c24183a0910f15bc4434c59825a045c4bd41038b12063c59587c90e7e166c56782e302062d0c10d87c11ac52d0e1008cc483df195c313862516520c4c59587c91c42267c4de89af14b22b2455e8a0f133a07bc43985008caf33042698b430b8216bc306818f0b120d0c32b8cc109a617042d78c59011610f232bcb29136a26ec2228b511c5e0f4432b4c5986863162662c16503f53306312899e8caf195c22f4b438c4a271a05fc0bd017e2d0c10b4bf185c60b4a598cac915ed195e0b287fc802b0c3c00b8011002a2eb432b4b1791e623bc3164acf831e16242ea45c5858e1774042815d0b892a761888cc08f43162402a87a0950b17cc4574a818b2a01541df8a4f972e0f02053c0891756111a037c0a700de11ba2dbcb2b057616da50fc217090a28260d08bf0887f2cc421f498b81562cc44c548eb8f5a35046a488ea928b35fc52b8d99128927ee59482bb1411262e055808d087d250631d8ce0927b138c193807481ef015c07b48df86ba1eb46a48d5d1b020dc428f8494919329dc53248a3943e3c5a443c205006e) (ReplayFast.packedGroup 6 0x2aa615080a71bbe28b24aac791106523764da899e90d70154410c16d0643163c0f9430986122ca4066832086673394780432193b62672186c5e117dd0c2618489db13390c2606d8309014e25545f483fd06410c26186833315fe036453a817d02f2029c14e829705223a0c3da8be9100a337c522822b0f320c246a6864f1c890cce11580a705222bac6098341066620a43068af7097e2b2c3da8eeb10422fa2199c30d14ca0c342ba8c1306822bac14e82970522298c2ca8ed7094618346bd83331bd22b2c55d4821861e2d423dac16b11a10c3605382a1053a16241a1856d0ac50c260008aeb09623b646768c29061a0c22374c219160d199e5bd8c910479191e71784448b8f32fc67843ed8a9233aa1e2c3fb0b1e38d42b740a7814e0f145658bfa878b1ba47798291047a099c7758ef305223c14374823d04ce199c1e284a3096a1ab41f68ef305223c14374823d0cce0f1425584a3096a1ab414e82971152339c2ca854915522ef463543ed822e2ccc5a843c593b62672053c0a713b626720e2c0af03e5049e011801f02ba219432340a79de6176c14880a70046006c37485dd0479045e1028646814f3bcc14885db07fe045c5bd80ad17d2041425f80a6822f036406d886b15d60a7414b8117000a2f8c1f6821a822f12d40e28a930b2a0f142e38127022e12ac1e445c7838a2a4c2e343ed82e623720e2c3c501b2036c4358ef315d60ffc2ed860305220fb45228bdd1476071445083411b9629d450583130b8d0fb606c8efd1e0a0a7414886390f6a3bf4779829107da1dfc04782370dd11ed618888211dbe29a470c80ad0f6a1d026e5c4bf06223bac5a84821897e0fec1888b5087db208453143c581b2036c4358aeb0c060a7414b821b00063c445f48edf020e0fb40b98307009a0f147848dcb14710fb614b829d1a990f162ca81f707da0f126e5c0d71e0a372c45c4f09904e3c22788c0af1a993c267878a669b97276c4904d4d840a2d5a5e1c5951c95237644c8a431476165472545c785221ba477985db16f6171c25f8d4c8b8f29d477980d901b621ac57582910dd2176c5bd86031e0a0a7414b89930b2a3b5c6e5821b02c6227c2e3887f000a2f0c31c8a4511ba28d26e5c2910dd23bcc2ed80db01b2180c53a8237011e29944148287123d2f7e2c983648d331f6c2588bdf1b96165434c46e993b61ba406b899c8dd3276c4ce89db1e1202b478284b509562fa4000810715d62ac44128829096226a437480570d321a5c6568f109e270a1c7744f118b2a298a784c0ad1e0a3bcc14e82970522176c78480db01b2128c25784ab17d221ac3018105020e029c5758f111b722a4c77488a1060e209c51d81c9121d3c4605c8ee69e1f15d453b88b09d4f0f347534f0993b62672376ca550dd93bf60668efc9e0b2ca40668efc9e0702e411f80b501e62d5a780c575007a0e2277fc08b0bb6398a77ec9db13393bee5398847137a2b0c38e4ef99ca609443f34ef780ae16540f94ef594c616540f94bc7941e2f1c5054eed9c8e3bb2779cb310f911ede3b987b69cab0c4472a4ef194ea29923bbc3fb15e1120e3bb857b0ef9098613085a90905375e12b825f00e621925e1c0d7053a0a5c41382871bae00042ca8be91de202bc5e181f300ae1c9a578c31116a11c66578886315221c62778c0d7053a0a5c394872d09e23bbe02b8e7c984316546104eed9b3a3a52775c3cd07a630a224ac20909293ba65498a629aaf138c6ab4ee7868239ea772c4e308be330a771c5fd0b553b8664888ac9dbf043401582169dbb2a3451d4c2388be10fa37eca7d1d4503b6148881f0f92204c611808f01da1bf221dc0ab087533760b28cdc9db7083462d40b9817202c45ab4ed9881e2ac276bc2051cb93b5660484069da719e402081d49da30c7c3a94ecf90b620ca766c2e305ba1d7a765c313141d33c66a08b29195228ac6784ec78b2a2a4c5ad4ec58ada0d0c66d459996561e442cc4e39810e38e25a3c21b10ca00dc5a34ebf925e36bc75685029d770b140eb4eb982d632ca759c4a109a6267a758cb2b0f22366a5dccbb91b453aae2b682010ea13a9e188838e96db21c45ab447587ee117c23a43519656189c5b6419b83360d444ac4a098a6e3c5a074c2b510d1038e07480e3087900ce064803314112d5e0fd8b5703f93a965958ea29cd72cac3de8e6a9d471e4453247e3974e3a6c72987e29d372e9c6ca8e531c7e3292738c6dd13b6217c3944e6b96561e444154a038fa6280a72cc61d108932de31d8791196e121a6dcca931b711b861af86e092f317bc1fb897898ef0fdc559409180fa024439746f389e61bca5a0c5790b0e2cda2d2c1190b4927c60518b72920715b401e86b88d2713bc1938c468c9f06442ca85d484b7029436e825a8adf27c410d43bd8d2609f21d6ca9307590e4625f8b40835f275c0d789a8854f2c5462f8ac91606362a038c071121106be15381af05120d0c26988a113ae2a4c535856f0d2e3962144ca9314c506be18284d3054e22844eb81a90f322cac1a0864f13ae228415383050f322cac0d4834109a618ac0d78a9312060f542ec856d07160e440828a1718ee06fc1448be9015e0ef2327cd4f18f22a4c2ba890303220f54327838b007a2ca44da8aa91cd60ffc15a862d0bb61112735c57515d62aec5e88acb0665399e1f98e3c9cb3))) (q (q (ReplayFast.packedGroup 6 0x9ee1fb85db087d017e02f80d71339017e079827b00be0c944ce435386362db40b583fb090a39e2192c0970be60a5c14e831b0652138c20480751dcd017e6a0832f001608246978a951a9235746c287b3197e093c6d18d810422025c02f832519522ca46ad851f06be0e645158297053a09ec4ad80f3145e28a47298329054239a424a8beb1cbe1f844e487e9063605c42c78e4b1a2a0c8402b85f91eca3a8431b8e8d08be355c76486870bb22fe41a9806b10be25fa343cf391326053c343405f852e025c02f8acf053a0c6c079832908be26743fac4e3095e330a240c4e30b59017e78b8f65052e0a7413d831b1ca6350419782091a5e2a546a48d5d1b0a32fc1278da31b02084400587b301e60ca46748d77162a15ec1af839900be3504197800b041234bc54a8d491aba36143d9824f1b4636041088b1506be0e646bb8f390b9203cc19480971d423c1c150882909022b2c5638e8d08fe1e9c5588d8b14421dd44c9877d1c7e2c441c88ec91cce18f2240c8291565017e02f8f39052e0a7418d8e53049e368c6a0832f001608246978a951a9235746c287b3012e3a84150829115962b1c746847f19be38fc36f8eeb054e3b2427183411cf1017e7098d8b0eea1df45f58e5f0fc227243f48f391e2e172404b8ea11e0e0a8466f8e3f1c8e3674650805f1d5a3b243fa80cd095e378c5948d09090118f62718ee689d30a1c14444ab9aee15ec2cb427b938e033459480f3113a2f6c1948097053a0a5c14884af0956330c274887113a609ec31e44e994c6385c4138829117a155423480a509d21c3a31ec8710ada18f4053803b08bd27ae4328d66937f176c0938f0f088926160938ee68913123c244898510ca00ec5c481d702be35aa240c4ab171e01d4773435386a601a45fc802909010a9e7838d8104221f7c15387e71a4502ce4df80a7814e02cc45649b79c9632ba24acd411a5e1252412cacb011610f233cc4ff16722afc55e42518f5a0a6c00588eb1b0a1ecc3ef8e531d923c1c6d1831b04a23be469182a6838b083472e411589de01541df81c51dbd043e0878115173d14be2778a808a532a4c53444a38136219224eca77093903ce07980cd133903ce59480f315da209450985fd0cf2128c06b899c8947290c5228097052e18e425180af13d615642a485510a5e025c41385288a5f29ac53a852f00ae1cac05289b7133914be14b829d0636136c505809b10ca0fec18c852f0ab9282e04b89b7133927ae04b8a63104e14a2251c2571552029402b87291676128a329ccdb1aa114be27183ca8a531ca44ce80a5136d128e4138a6281e720945218a450cf20a7414b84a301e60c94294852f165207cc02a863913d503ce5058679104a03cc51981730946290c522829d052e194c06b899c8ca718e4554805703e6154453188270ca61ca2505cb29019a267227bca7709ed27ae294852f03e6015c55445ab90ca2d5a251c99d0cf22094079852b146605cc2dc829d052e18dc25784a311523a4409384d71162117c10d8309011230fc70940f3948a290c2ca8a9301e602bc4ce8097053a0a5c06d80d9019a138c1818be9100a2ca473e81070c7201342d588ed1dc901be22f821b00de10fa2d5c29d052e036406b84e3100a3bbc55a40f3947e267414b829d184216540fd8bc31dee2a4c5488097052203340798b290b7227ac2d548258cf20a7414b8825133a035c505899d052e17f457684e306822b0c2ca8a93080d2b0e5768ae715ba17f44ce80d7019a2ca44128679053a0a5c51b8c170a5e0c841a980571552301c4748737104e327a505ca35147a14a4295852f151a2a445498ef7178603ca19ec45f06220cf237bcac70ded20964128173012e0a7414b899d16ae08041028d568e470c4c3ac40f3852e0a740fd8097019a2ca44f5872309c607ec42f8341061222b40798c9107420c6450547238e4602944388b2495531c9c39580a51d2527ae2e189ea904b05cc33c829d052e17f42dc852b14762a345488c211dee26740668b2913d516ae27185fd1cd220942d58ab919062ad44768c2908be3a3a412c4e3104a1f4c3918341061222b447680a50bba0c642388a0b96fe0f224f5cabb1562320c412872692db26d44d1489b8686298a40fc5ef16d11d060af8a0a8cf319e44ce424199da022c59a845f16da057405a82408dc320d4767467986820fcc19987b517d10cce18f889a864717f42f98ab8863705941008b56861309a445642a79eca0a9c37041bb82d621b40dd81fa85fb13646614097812e2ca406689db133907fe01e85750665061653a84d1067e3c02088c04d040a07fa072c03b040a075a053c0e501e6076a04bc09713b62aa4053817106120a7414b85f90b1e095c12f8321014a01cc6488057000a2cba04bcaa9014e05c414e829701ae0c142c7805513d617e412b8b05012e044407983fb07820c6c43240a7814e276c4ce40a78542029c6ef8c6b014e2fbc5758719019a0a4455d864315962afc561881f06821ed45f4800109620614187874106461cc417e8edd12d9061633d8679024e3bac187818498d7029c06d87b507f92fbe3e48b309623394c5f58e5f0fc227242938c9b1d5a1fd41f788011d822fcc59f8f1f1e621e6c299836b1a7e19b47968f1b1e162ecc75e8eed1d511d663ac8b11141e15d44344be38c6215b42bb8d7b0435) (ReplayFast.packedGroup 6 0x117c02c85fd0b7605d202cc45f0226041c329864b00d635ec1e683111566106c528805918c1029e08780b50162009c2ca805f09e2025c14e8291052e1f2441484b11136087c08a8ac5014e02cc05685fd19b61994329864b022601ac6bd82170836106440940b3814e16e42e18652815b025c02f829d02da043c01385951052226c08a8ac501620a5c14880a702c62ca405a84b1043e13c466d845f022605d40358217157602bc0568acb0612076c76980ed062202ca0bac3a119862d9c19483191c9a2dca089c31f0226330a0b1c03d1036181408284d10711045601385951151043e01385950aa2264a086ce8d08fe34a2083c5c312c502d601385950aa2264c36f8e3f09ee34bc54a829b00163ce40b6805f09e2025c14e8291052e0a840948a69184e15d45318da3063636143d980e5105222f46a880b50b86380c74640b588fe054c0b181751d4222f46ab8d511d92170c1538ab31ca628045ea40b18f4e05b45768291053a0a8414b82a9012e30ec34380270b2a017c27885b90b62162427b80b102e62d5c5b68205040211cc18c806e816313c45198a39065223dc523833d18da11cc03a886516da2e2405780b91dbe39ea013c29d052e3b5c01380b11876025c02f84f100ce01a40358291053a0a8414b82a9016a117c57680671e06183205ac46f1dc610fa058c05f004e01ac0348097053a0a4414b898b1dae13c405885b9021a2b4a058c4f1185617f422f8471063202d40588aba81bf0d0c71740dd9072211c59c402782da017c2788097053a0a4414b82a1004e041c06e8e3f0dbe037c5f48973042e3b7c3028ec9197e00a409489df0f5a394c1e1829b07a623ac0058d850f66043c06f8edf00be13c40138107042e00a44ef89e113a21814594832902da025c14e8291052e04545768e23146628d468e8a5f140504561e183d3063207cc2d180b1021a101c2fe8aba821f3ce40878ea105522bb461d85c71d1a196423f8687054e117c4b1410f87860f4c72986df1d42196467883fb1a2a043420382a70bfa18dc746410d813616e42e1828281632b2c56485dd016230a206fc0df015e025c0138319053a017c14b84f116ae392c05a8e13187616e42d8820100dd037e05680af004e0c6414e8291052e2b2c564866681bb009c083810d004e041c18c80dd053a0a4414b80af01be2b244be89b6821b2fa43028b291376267a06fc0ad015e392c3338acb1dc616c47098c1881bb0a7414b87d31706037410b40b586123b8202cc0ad042d009e06f8291053a0a8414b80590552009c2dc85fd1cd23b8c76b8b6d08be02d4058c0b10479037e148829d05420a5c02c82a9004e017c27880970b76330a06ec0af136d0166013809716ce16e42fe805f09e20a4414b8e6900b21fd41a0898f08f21554087811480b3009c2fe85b91cd2025c5b3805f09e20a74148829700b2009c04b805f053a0a5c06e8b6709e202bc4b98edf02260bcc661847d18b601544768b7f0795037602a810c80b3277c02c805f09e200ac01385fd0b7205b414b81131576208428780af01ba0c2445680df04ce0eec1fd851d06860f2202cccc308fa11e4087845f03c611e423e845f00b2316a0f1c3c100ca316a08ac05b0649043e00d826708622dca086c29d052e07ca013c16d012e0a7402f8297004e078c576810f03e604540b9810c83c7314445780af022625ca086c8f711fa28ca070c76f0629009e12987a700be277c14b84f1004e15642034027997e093c3d6829b11d636140b681e304a61e9c52b805f13be13c414e8291052e3ce4013816d00be13c404b8ea1053a0a5c15088290f222acc6018e8d1dae2d0c23f8b9f1aa2026c08982510a1e38fc57f8b28804f101c76f810d19ce0fb4056851d03aa206c29080e1004d094e02f84f113be025c14e82970b8601d41a9847283c7017c2788097053a0a5c1f98b9f08e611e40f1825316d9078e03a8ee118b602bc0f181651b0e3b7c1e5466588f2117c60c85dd086302c411e8431047d072e59489c31112232c34081cb043905b62c785f902da025c14e805f052e0c9c27886651dae0fd46ba416d8b1e025c193805f09e229140b6802b042e17e4636482189e2085c4ef802b8056209a0b6c297053a025c02f8821009a05b41938b6d156a0fdc3d385111ae61774291833c956b13c46614a4593be017a469c89f19690af615e86110ae631c2445c4051115145628a88d28fcb26d44cf47e18fc21f943588e5e948717bc6474a2180aa16241df468989de028c18f8cd8823f0d7434440998242026408f4885910a290c5e34a0b86522f224e9cd491ab924ae1398b2280df0fdc03748e5811608ec6af8c7c91270d04472408181021cba408cac9064516ee2fe85bb156118f601080230c790cf6011801d06791bfe30d892a85c32ca431c86fe85ab0b541708b3685531f4c154480d89a219120e7c771039e20444068a5514190e1e2b8838690f7224c43d8cb492ff26f44cf495b9b2e36b209ac05b026907fe53a81fe80e701cc055846e904f00a41df4645958e19123fdc4dd08ee330a343c3f71561147e30185d881e70a1c66f405f81e62ef402f450f85221814056850e8267180c6ef40f380be03cc1948097053a0a5c4ce84e3095e12d43fa8e790266339c2c48cad1632015c22f847d02ca3244456885f0ff61e9a192c3f31d09)) (q (ReplayFast.packedGroup 6 0x14344b04099813236d41c182df0016206c41087b31b0635dc595885f0c1e32ac1ae8e6b184d0b7e6a0832e8243362c2bd895a8133209c3fa8609104e1fd454a829b0132209c3fa8a950536002c0908d771b061ecc3ef894508ae0d7465587dd053d02666c588210af61f7c6d68d971b0636146bb8457053e1f241ae8cab107a35046a48d5d1d3a255439080990682267204cc05505be0adc01380988c1332fc1278457152a0a6c6c2881b0fbe295c4a28d77042236045ca8da28243209c3d38d3d104e1fd454a829b108e00f43de82b7004e217c46187e507ee049c268808b0bb60484220843d025a1822423c457103636143ef82111ae236023f2c35d19561f92413c7f5152a0a6c6db83831036115c1278cbf056e030412847f58fea209c1a18d2f14ee3a8a413cdb70706209c40d8847057603041284847997e093c47548279a820cba410cd8b001615ec3dc481f8536206e0058d850f651fd640d8d2f0fea1eb414d800b11d636143d987df128a295c5ca8d7690371fd43d6829b001636dc1c187b311d63612199c3f50665205e4ed899c885310a408447f5849e32fc06082bb05ca01540b18099849e32fc268808b09de026425b86088f030cbc6bb800b1b061eca3bec5fd15710d3616582bb0e750d1e1a683468edf2a4c4c945e385762eb21c6c5e31af10e161c2838c8e8f334c3a38cd0868f130c1a3803d08411da64dd899e880310043b446b98026205a048c09104351ace02a859503ea2df461040ef85c605cc07744f58116176c58042ef85de13d45ef438d9c1e0e32340ca75181919f60458b0086cb161c1b246678986224a32fc65f1a7d199617182dd11e518fe1f98e908553062c6f78097055118ce426874c8b8f1e446cd437f862622241bf416182b2058428c850a8b770fdc33e45b59d420afa2d1c57b1999153e5648e83043a2f5c5ce452184d211f45c243d987b20f22181c3031c1114762ed850f802a14342e845039a6233fc3588780898324bc26044f781162aaa061c4c7018513066d78502896b134473144a7842e00d450f441996561e4420c448f8fae1aca119ca3f046512262f082c9098218fa239cac714fd10fe1a586250ac510c60138e248837143431382f2877b19cc1de441997622caa1f6c2c70c150f2e04586068777129c558435592de18ca1a9c0cf0ed10c562a38cda86132a345378a6a828710f4221813702850bfe22f821b063211ca179c3f7103d0aa63148394854f134c25f8cf2853b39040f941d39ca61b7c3f340ab8156023422141b18362074a148c4d11dfd0a0e1ec82c284a7138c17f425183161232090c12118ad0466570835709d6015408c8504848300f42b684c706961ae211ec31f047902661ae8ca9049e026465f423d86aa0efa0f1c01d153905d64a28d8c82db18ac383416383160c6a094c5fd0b6a2ac208ac73713aa1caa087c4e3080d04361a08d2681db054c0a88f1281d30d045a640b59596176c70940b388be35442fe817480e700640108c28804f009c15085d900e603b45a68ce700be277c6a0832f001604a44758d850f6602d46bb89451b462c541af839901da3b2479c802702da025c75082a101660a5c148829d01620a8402f8aed05521a1c67680e9021902ce6c58ddf0af61dd47b2877d016503a622f8107087e0c641e68e9100ce1d4c1b3848506d2056c074410d9e1e3b5c2ca8a68820f117c74f821a81db009c1f984b506661ed45f440b5816a29dc148829d0aea039414b80b1012e2b2402f84f100b21f2455940b5816a0a7414b80ed1dae165453440ed816a025c564805f09e20a7414b8a651052029c55940b58542009c2ec407380e6009c15085d880e732ac1ae87ad0536002c02f8b29019a277c7298ec9004e05b404b8ea1053a0a4414b82a11e7223ac6c287b300e603b42fe8073165205b479c805f13be32ac1ae80971d420a74148829705420aa461d85bb1dc602d471f86df09a238e467384d108fe3a343d6829b001623ac6c287b31ca603347648da3054e3a4477f88651ace1812076c2a915da30ec746847f0d0e02d471f86df19ce368c15385db0ba102d6148829d05420a5c15489951dae09044ba407399560d743d6829b00162ca44758d850f6603340b68f3900be277c7298ec9012e3a841508d8b14ae01cc2fe85f31eca18dc7348d77197615ec1af8399016a02cc37e8dc680e701cc594859500be277c062802709e20a5c203848502d62342039ccab06ba1eb414d8b2911d6361452b8d8b00161ecc066816d1e72017c4ef8e531d92025c75082a11326127471f8da30fbe317c1af80730bfa17cc7b28637016901ce14b8291053a1274058805f018a009c0768073090a05ac4c140ed853a0a5c18f83190c0a05ac18485aa81673a347298beb0fc2397c29389c9016502d67468e3f0dbe2a2c3f38e5f0a4e39d4059cf07021902c605c8e0c815b3ad475b848f1a2a2c340018488814f0c6c02c407393be13c473d809b19de097202cc5f300b101ae04d807304b901661fb8d50804f0a7414b831b004e165414e829100b201ac01385950b1213da035c0e509ad016604b80a70252043c05880270b2a05b402f8291052e0a8402c855109ed0166278845f020e380c746847f1c7e165475080590f5a0a6c0058c271b0a1ecc36f854f07660d0479c8e531d92368c153405989ae) (ReplayFast.packedGroup 6 0x86a1eec03904350d761ae8c751a82047a19ccb2b01ae0b941514309859621042ba8dbc838317f42f88a3a82b317942f689f480c70704031862b0aae15842a98b9b0c26187c0ac830900c618ac312861f0c26154c2b085570382056417183f316561e4453e808b09860f64221844106262b2c5078a6b14262aea184c4bf16562ca417183f30f2229f42cc83d9181e0c245358a9107ba0c4c5948af909c60ce42718001063e1a6219cc33900a60dd4282433994fa2f9c59483f3042e216c2fa8067187e333c507863914820ce21eec15b02a90ce649684fc82b32cac1ee8b290986022c1f987911062109402b804d00a61d7c3ec87db11b6000443f88bb042e057c0ac833907bd10965958af907ba2ca441884c301160fcc2718791047a32b42c68329041a110c22083130672057c45d821f0e962d8a1efc45f08810f76595879118c90706031862b000e2caa031ca7d14d20f742ca84250f222cac30b86230c521e5431d84bb07760b740e085fd15d617346ab84e307e60f7c03141c1884a1e44595862907ba2dbc31d82dd0eae2ca465b82cb07c22a445468ab119ae0704641877e87772bb41dd44819bba15ec64c43dd896610943c88b2b07ba1c2443b8acb090208ac2508b290d0618e44dd86f2890312ec2ca8e2f0e121a8454f84bb159610942ca8791165618a431b848089ef0154172865889430adc27b448189020fcc10d84a11c791a861f984bb09c6165421287911656185c31186290c76190c0948aa50d41234665f88d08e1310943c88b2b0c522fec25d84250f222cac31d870891a328ac34f480584123572384c3f309c6165430b86230c522aec4e585fd0d430f7c16e806311da01ac17f457d89c6007418c832487bf0b7403583de87bb29f42be83dd179915f62128791165618a464243df8b2a0fcc27182dd1316355c00e8bc318b605ac38480a110090f765098dda87b311f423c8eda85f727444d689a885871a8427f8ab8851f08246ac406586320f62031c2dd11da138c30b862300320074026805b16b6018c18f83df00ca0f741618c5b051e068417d80a10afa179c48448cb831637ba240c34109011dde2688776918716542c48a66915f08141008d5691532b1c587451d87ee147244dc9db0eb9224e01382ac90f70b0c1ef85dc85870b0c6a248518eea295a28ec5f10a39213608f8d58908f362c2bd88279b2636a2127c24f18ea35046e64825841235920bac7b102e9115e00587750f66295c22b482187ee26fa016c6f50059206e73b8c9a8fd339dc65047e59cee1fa23f0ce7519411f7e5f587e08fab2fac73047c395161f823d6ca8b1cc10d7e6d5835e865f0cbc6c1477d865e361214dc29b1b051dd614d8d8480170a6c00546cf93f21b3a38fc9f90ee91ad64fc8d8086bb0d7435a470186ba1eb2127c24f0d690c0e38083028dff21ec10c448383162d1a12cc25909051bce1aa8c52866f096419b419f8be61df20b0c19f02c1030e1a080c284a309445954073803e01ca351c5930dfd199e1f986668d0329d4780460f958e20922e3c2e90de5168656b8a8280670d14019455b8faa1c7a200c0d108010e0e2e38b2a82370b8c052811b0e590d561aa8b28857b133c15e433d86320cf2124c9db135108c6432858c845f1a8c11782310f222cac12480cd0c1d092611780991c7e29f44cf88e118b108c611886a31b6e3504197855b197e093c475881b05ea36341c18c6f15922c0a118c22f0b8e026471f86a3045e08c43408a7d14d6092441d87c91066216c4318a8d0f9211443e18e8b0b411f0e59c8721935a2682340c1a30c4e0b7415b8027055908c660586a2845f1a8c04c8e3f0fea15b40c78a4b02be08c41178c0b0d0227bc18984d11535195614f8d41065e0e0c32a87211b451a8e35187c30fbe1f0c04c8e3f0f2210923efc7f5004e278a3e1cd41065e1a8c655835d11d6206c04c8e3f165636dc17a8d8d0caa368c0c58def15921dcc428899e8d47350419786a30f861f244108b2b1b6e0bd46c6838311d6093c65f818b0fbd1a8e351809919be38fa3efc7c914e11a8e3ef81910fea1f9404c8e3f15fe2b2416382eb0d462aca3facd41065e0a7c40d8db505ea36341c18bb90ca91f963ef8d41065e0a7c40d80991c7e32fc3f2824f1b4619541cc8d8d1b6a22fc5648ab28fbf026471f87df0c761e4459587e5019a0b743ab47e59376267a3efc09919be38fa129c34104a505d63d981748c1f0b740d1875688af363417a417582ea0bd2212ca7d14c90e0e6c28a56813310946978a9505361fd42128d2f152a0a6c22b87df104e0264212845707061f7c30787e51b69209e6bb8d83053e25123fac8210fbe295c6978a9505360a7c6c247e59a5e2a5414d829f1baa195465f824f1ae1183e6da8db7138e18a45648e1288af10946978a9505360a7c40d4425884a3504197442580161f9404c8d7708ae183c41083830fbe36dc0908d85084a339a3f2cd830f660e0c3ef8db7128a04843ee8cab06ba23aa37ac24f0f591096475824f0f920d746558cbf018220ec15b88e313be286437a87731592204421289428e430d745d08caa8cab361432a460f9aee183c1c18b951b6d19566c082108c1f115c15b8d7710362e5430780c104a1183e65f824f11d5182634b865488af35dc5958db50706206c41088eb06ba32ac42f860e85bf))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2c4e38873068219e44d483890716242c0f28313173a2f5435b88b9043a225c3a4410d89b60fdc2f98ac908fe3a840d48f17165200fc01e82090b921344746822f1c7e32ac38080571ca61b7c3f38f070a4e1fb41ea8f39087e36d41a78d411a5e0a7c08f87751aca08446c68ca51b763ab47608381100230946c58307029e2c442da8ec9076a22bc08683411c4a2cfc65f8f1f1e621e6c299836b1a7e19b47968f1b1e160e743c38daf0cde334c66888df0e1a039c40b81d7171215d40af8a1c887f009c42443d58bb2146427b85b0869f29dc7524331831e15642a889030461030e1ff80c283532ca402b80cb09b503de2c1850d087d032e1fb83270b1e0a743fd82e305da205c2c68c73058900fe28788890196351c53a805713621bf44c98ef1035203dc198869d069e00fc47383d51d8e0d046ca450f81963bc40c8899500ae143c06585911de206444ca8b2900ae27246a384e314ea0d64384899500ae276c39782210db2199c1a085f30c4625c41df81b305c60c7c4e1450f9c2a143a2ebc6cb1b25164606580571de206442c880cb14ea1c24594872f186e1f1c53a8e15123e30041ff808f124516464ca850f8b1a080428740f7911226c407b40cb819616446f080ca8b23063c2c48057139227ba07bc1bd036a29d447340cb819603dc5dd899c81ef03dc59480571bbe14642d884f78b1217cc1fb818f0b1a2b3c10088710b762c9404d80a110ca1c145e0437d80be212207bce150197162407b80cb13d21e5c0c881a900ae1a544e48a75110a1b4437d8c010439032e59483ff06ae162426180571c4a2d6c0c780c70196180c1be856281ef03dc27b8a7500ae29942c881911382163470a850f840a016470544f78a1a377a251c83510b21ffc3a6446f90761e443db40f781ee1f245648af6863b346c4c540f794ea164402b84f702e229d42c884090bde015c287818f01ee175c2e9858d03e6081c43882ed116a151426c831d094611ba27bccdf0322272221fc18f087d10c6193894f07810b0e39b873505850eae1d583b30baa0c92009cce90f92004a048c4f70121004e41e84f90e7e10c400949c98be622bc2c6401380261da2450c5031d2920166a488048df729d40e48aa10df5206e4148a648e5f1cbc77848178316064449a472f83521b4237dc17902fa231a183cd8b103507264508a931476072418346cb84123592196c6f510a20824423418383060cb2218c629097e0ffc1a08430865b06d4196401380261f245648ab280271f2427c883d0a0e004c01387c9107a141c3148833034a22cc70e4013802633a2156c2dd012e0ab226dc7c9166107be42386cb1b5101f65648a0c8027004c27c883d0e7e1f22009c01300ae01f20dfc1ef043501f6013862703460b7415683430b12136c32c86fb0bb2066c0df86030826395c1fd807d01261cba009cce9153213e441e89d500ae205c0c581630026058c15e818b0be60fdc5d08a631dea16540b581f71cb2080c438825d164a272476349d58e7e1f22423cd65108d004e2f983f7184a26742788cc500d6029c43283fb0c9e00ec0fe84d7168a05ac242800d0026108c0508341121226743e084f108d219041d383a904612726050848489f313e43e446198c3213b24e1c217031a05ac6eb81fc937f34c43f449239172248c4dbcbc7159639ba4d6c9bb0491204640885d0934f12fc1a08df4931f381446d45619c8e1582298c5310a6a07ca4c5c6971a6d206e6b2881a92fb35946ee41c7838e395a413cd7f104d1cee0c8818b0e7525be33784c092c71b6c40a429d82e2163c14e49618322063c14445618faa15824adcdb50f59255627884e71339250e03b84b2925b028c2f989088d1f2a4c5c844f989f21c6c4da89a889f313e41fb8ce883db23fc5348a33146e29e40f644f989f212fc269899e865b0cc46a1832c8a9f06444a144f989f221c45648af7181e0c44432860d0bfa026c59244f98a9e06d4020818305c6015c496895503ee16544c9849d065a1a3c27c833118f215d43a849558322250e0c58bce925b0b8c02b892c8a9f33a42a785db12a9245619384ef1229153e02b895b1286153a4adc94305c6015c5e7818b03ee165453149439286176c4aac871107a1104460808f0e1a10ca4a1c05705c624b60c784da8a9f0b8c0c88e910bb638f443281f70b2a06441718a691e1e217c6f3418182f205f40c0854e91ef36dc0138db491e717f42e6864a91d715b425f8b5291c30ffc25f8dea8f7f362c2bd87be91b71b7c6dd45e98af617a240dcd930f5b15ec64c44819aee12023afc08b152d02a62578ec880e302a403847098f2e299235dc83d0d75129627884a51339127e269849f133d01b6102804d00d91bce72387ac8da3086444f88c488d711ac5d2847084bb0fec12e89f486732cac3148338813f027c36846a1937627ca33bce490ced1a660b98a268d073a5474b8d351d1a26c471f463b87f2324a311c9db10be30d230fc58f09ed185e5488af28bc7178c594407b819e01ea2e3c5f70b8d184e0c7856d116110fe2b6843e8beb38442a987e48bcb20e46e4459984d235ba2b0cdbb1036154e3588e5a89772cac16e80c50ead12ce019821684f334c45a5894a842b02841fc821484bb026c2f3827904b9011e0d68046894326ec4d0444389e2138c4d34425879e13741e443df8b5a) (q (ReplayFast.packedGroup 6 0x29c02182bb10e606f214cc0a50ae215cc67d429394c62994509872303fd09b63e48acd157a26c44ae8d3913a223fc27f4259863218f20decacd157a2b74573899f135606f4129ca5503ef2a34534413d890a129420841158f9204545648322822b04f44e38253107a1f2439d84e315320c6c1d58003115e355c5ab804d02e605c40fb80a501460454136825914f6241427d8a930b162ce427f8a39134a293431c86ba84db271c1f984e30ca615d463c413d8d52094c54c883d0f921cec4e3826d037204f445e42538d520a243e489c71652094c0dc819105262ca43e48191116600f4420857518f10a4e09e8ac9064504f618d89c707e6138c6ab85d5006e164c2bf83a3076e01b4661813d04e60b444868c788373130c1f988af040a08047718e39037107de4cc88af076e07da136cb8f04a7390c1298b290f922b34191826d1a8e0a4c0528289180a36cc6e94293807a131c271846907360e2c2ba852884db0d04721425993be301a129c4091c7508c65f88b42836f24340ee4003802606dc3c88d9b1652000c3e4883b120e2ca404585e2837315f410d41b796520b1c594803d0006131c02b81b70682223c0dc818908420a24271831f077e165453141b9800606dc594803d00ae1f245648323115e075c2a3858c836f000c594803d00ae1f240c88ac9064622bc2c681d70b2a135a094c03d1d750406645859e81972ca4263830f084102ee2c7825280072ca405d87911b36009c2688003011600f414980fe81871f2437040bf93a21c8205dc2310512394c7458cab0e0234bc1ae877504123b2459480571e723a8400181b91c7e08bc36f87e71e0e2b243068ce9184a172456e85c10b5e362c52b80bf0f92030c4378b290462000c6128ce90b821f2443a81b9007a04a41a6831b00862ca426880bb046502fe746847f017e149c3f68cbf07de04040c581b71b6a032c6698d8d1a823c5c65282590cde20046dd8ebe82033b2402b81008467395410d41b99d161f240dc42319d163b2459480570f9206444e3800302523c1c564860d19d2309456e85c10b5e08c43068ac90f922ca406182d3007a089c6028717133908c605d8101133a26546628230820332ac3808d2f06ba1dd41048d41023e3594108800b0f66211c1cc81d31d1a149c750847f0fda0fbc6c58d930b92394c5948f391c7e1b7c05f84d1194a36ec65f8ead1d822fcc59f88030202163c0b889c103f2175411941019e2e3c7c798879b0a66091469f866d1e5a3c6c7858bb3057e053c12c895b19a6334446f87470e8a0a8414c874314aa0c6c45c8ecb0b760aec080423388be2302113c2871d32220450d8758808708142ea80e5008615d41898dbc843b062c0c8864883cb36841368d9e837b2b3455e8add087106e64ce8a6511fe274438d8a790f3e20d441941b78e1a205a0dacdbb0d5e1582001c00319d106a6746847f1991030e38d899c80d726e42d0403f87ee117c592400389b600fc0de81b90d2a07940da81a91652030c0db843f00ae17cc001821d098e10241a08e25018e01ac3e4421d887e1f247458b1310e6087456e871b0d3507965468a6d0465000e01f81b9036a06a459480c3036e17cc00187c705f2079405287150812138c1a08a891212205c16986411c521f04432821b02ae2e220dbc1b90d2206dc56d87bd0946217c11382d311020b1434a8691044e332c42f81b9036a06a43de86bf007a138c2048d3d068217cc08642c5807a267c4ce89ab136627842808758844f1afc3bd421d90e600f456d82d3126a1cfc143883f133e267444089ab13c214043ac41e585f21c5c4ce406b89c60d0461e8359007a043417189c300d6000418f8ee7050e0efc66e834d0a8e21a2086c817126a1cfc1438e9911020ca41848e1b1cf104162788a4f132d00fe01f80c316520434594803d0d2e390c2688adb00ae346c3c2831d192e327414382270eda25345478347111e0414503410d9c860ffc34b84d100ae240447d835906823894063851f14c61e5c0c88b9904320be405285f313920edc4cc410588420c3c340403f965200fc7838209045e1b7c72987e709a2030c71f8cab0e02015c0868ea107ee11fc21f85f31b6a35046a48d5d03ca3c5c2e48c3b1b1621446c68ca51c221fb405d821d1e7202fc1a78cbf1a5e0b142f9843f07ee00f4268805706b20d0445784e31c4a3a9c0638105032216346898313061e0c244e187c911650416268893505c6270c199831f020a0efc0ff88c2858b047c764830707de053c40087e11d5a13043e48b131d162b7416240bf87ee1d8475c8689090a02fa162cdb5195619bc66988df0e8a1d1c3868a550e7e1fac5b2421d8662176205dc08700e2026c23e87c10175079602b81710b1e0a7419382e3102e27040fc843110e2129423683fb0a75043671380c3821a1a546558701021a06d40dc81a91a5e0d743ba8d5503ca359410881b719a61b7c2e48e8d165200fc1178e3f00ae394c21f87e71e0e36d42938d8d194a36ec26d8ea108fe3ab43f78ec107aa0e046a080cb1e723c5c4008c251b160c1c0a78b110b6a3b241da80c3167e32fc78f866f1e6234d43cd87870a660e7437841e59956350408f41a994ee11ba086cb29007e00f4268805715920434549869717760df426b81a9031e0fdc2c485d90b1a16c416241a98a5224445c88a730f92) (ReplayFast.packedGroup 6 0xaec0c581d7036e0c4c68981dd0376108a0eec2dd007a0aec0c581b716ae0c4c0b589690c0907160c48b2b05762812094c31303fd02c60c480b91592071459584d1057a0fdc15d818b0c4e18742d781291c7215d453481dd0b2a02c20e2c18916560aec50240b1852a02c476b8b33038907761fb8b2b03160aec0948571007a0af415985b705ce24ac1398313118207720d2c9df12d502e60c48b2b01720694314877314ee25444cf41a583122cac16e89e514ee0d6a073c77315b629dc3dd888114222f3450a874a8173062459580b905ba31bc2df89e5034a29dc53240b9831231bc5e6818916561dcc5648e33062601dc16e81ed01ce06840b5886d069a2f0c05c85af0b750e4e43389e10c2d0e0e1068e5d08bd07161fb8b23038a16ea1bec0c1091909d679c879a821b09d4086437187c219d21b2cf310d090d6e0d181a514c90d3e42e886716710d36595819d13c90cc61f78330869308244e9402d841200b216dcc8d05b50cc649d8330868f3c2c16d433385a23aa41f782c5066320045f982bf19aa0914798879b05310c7675e839c86131ebc79742f98a36200a177c51b1e410bb659f880285b72cfc79042d39d5e3b0a168cead0fe10b167568ec285871ec43dc400b80161eca15fcf6510150a867b287aa85333d941d8429394ee2082048c0cf0121039e24280e682ab0fc40aa421991a60862006c00d14610a0e1a488ea817f17dc05f413d85da04f2082c9df020909be2c2861884db0a0c43d4233804615f204ec0cf0139027e04f8b2a808f0d6c023423191962caa113c5e5165507f60f086ce83ef15ac24441ef8f9a1ada0f6c33f066500ce006803283c30d7435a402d805a35720e8ca6d151a29a20e7c5270fdd06f617182dd126906e601e856d079a21f20cfc0230eed062600184da82af276c4ce4155936e2832024c04903f900264308008818f12fc578406b8c3617b4177400380d6000c06380270aae0e52092c1250b49039e19984b2818f031c2ec8002818f000c035862719d1013e027819a817f0bb4272406b870601ac56487c918ee0c8c07384d1007a000c2b6818f0b120d0c00285fb046223d2035c7c90006039c4398ac9064631dc002834309a200f42b6818f00d63a2c53a80c7017e14046198ecb15d20e4c1e68864818f2b243e48c7719d2039c261835909c60d0456487c90646000c2c4818f002a055c3518e25018e17540aa86031022016416d85630ba6048c2b3831f0a89055e2b584d482ab0fcc2718acf0636354209ec5f706c904ee5a1821a81cf039c3e48ac91565039e001818f0b122ca441e87c90a0e0b8c76b8ac9157a17f418d8d5701cd048e10b860302ae055208ac6c5148e0cf2086c26f07f5040631480e481873a8406140e589c60d0463440c388ba3ab43f085530fd1027e3e28797179d010e068809e807f01242a14005813611f459240038f92010c41e873b000a010c54c800307e6138c18d80a71aa217f47344005821a010c327899301c9000e021883d0f9222cc2a78101063604346df8863000600143e4845108be36fc43180c315920c8c77d8c771aa22cf459284f1014a1cac39b86ed0585001641e87c91166153c18d845f0be60fdc053803f167a13c4052809b0e56086c39b8005159218e43b881cf0fe61b9c4d0410d8baa16545314101808620f43e488b30a9e2bfc0728ce901cf029c278899c81cb33a441e87c9116608142a7804d03fa05ac2ea864f01ce336c26b404381ca0624594810100860d043e4835909860d3401e80cb0d022992080c1151ca603940c58db50f922ca439d883b008619546c6881d053e08246558d2f1a82047c1838e050fea074c6c58ecd1d9211fc79c8ea1159217241918ef1029e1b7c268803d1e0e1f847088ead0fda3b041f78bf3167e200c0808b29007a350465582090036007402683d302760a740918f17197e25ba080c10d1eca1194080410d821a008c6f340e580861f247668b29069a2b2419184d1007a03945948eb10116009c07f40e581ca39a414940e596523bc401e84d1069a0c6c072810d807e026c11940e58baa151c07240439652000c3e48043027a2b240868ab2827b33a459487c9022a010c3c8813d1d161f2416e88b310e620fc3068add133e26740e88a5503ee1e7a09ec13d09e2267209ec19106363b2423f8ea11ca61b7c594822f0fce3a3429387ed007a32ac380829f0eea08246a08d2f023e35941088f39014e007402685d50c9e08141e981230276150c0fe8cbf06e23c5c0b9816b03de039c1e38329063e28cc4a18aed1b6a21cc4ad8d8b1c0a236c3378ead125e3b0415f8bf317660ee428d8f1f101233f43c987871b5e02fc4ce81ec821b1f240dc84e306821f2445f88730d462b24191803d03223a2c09e803d03221e4417182db11660b4c41f8841171215d42b8857302be33ec506811b021a23a209ec0a70baa193c1e98995168a135a086c1e10a01039e1d3813c80872b343e481911c7606f445f88730d46045412c834106b2067c45784e3188a00f4268879104da010c3e48acd18ee067c0c8879105c60b6c459810d10820a646024043814e01341e9804300da2924073830f0eb6270a0dec1bd09e226720dec7c9032238ec01e8791037a2b343e4819118ee2af471d819f007a1e4417182db05da0b4c02182271aa2301414c8ac0837b))) (q (q (ReplayFast.packedGroup 6 0x2caa1d8c3b11655067e314819e88df00b44124009801211bc48841ab835629744b986b88b032afc56f8abc80f70ad403d8d0f16f5010e4e28043042d0b664eb899c834326f4539871c805f0684017411182e2163c08842b185620b621a9c40506a515f655f8adf157515be334847f063915ae0c780970c56319a2adc1690435156631584668aa7100467c45518c7e041a2a7c083087915361a58c128a8f279c1e3420d965228ac654820c8a8b35dc65487011a820d246bf8189090110964b9802e80b70d0419384e317c2016c2b7404f81a6013a046c98f011a158208bc9bb133d01161d5821a801b062c08b820502b635a410b804500190dee0c581bb12e6129a19acb2b056a062c1728a60841b24e419a808d811a394a0b3cb291376163c7178327084a2abc3a9876507a20dec1ba8c0f08f6117c10682d702ce2d5a286cd410a19150e78385c90cbd14f601f8f168a63371428d451f80062caa28dcea108fe24ea287cca9165232fc515871e88a33504228448184121202286c209109906a675081a88a0f11fc70344ff8bf21604193805b1aa113965658598894336d4315846c830f05940c341ef83ee160c0c78acf07e6138c193817119860c943fe853d030d06065648ab2807f015417284ef0316187c01f85311911051627781451aa101c659484a113a227844928181165226ec5648885118e18e403881ef06aa212c429867b0a0230cc2728bc689fb26843b2897a89f72b2458144f7976a2a1c244407180e22ca2272c87f126501c6361807089ab0b9c422403f831600fa12acea108fe0952260c48317e5128e0b58c20892f36d4314846c891b1e6453244898f123742241c47f19ed061e0ae8186887b08e42208bbf087911be42f8aef190634b2233c2b508cd11b66da88f7072911a615a818b055902be05786b288cf009c471405f80be238a0fcc205009a07e2232c9db1241105e00c841688bb2fa424b44238ed6108a20bc021119e2de46954415938a0c0a19cc415082e2cac0d0833888a3062414740bf8b0e02fa226cd25165510fe15a8117198d10e616e88ec81cf2cac16e80e688632cac4b9895e88471e342ad44218fb62ac21eacd771b1615ec1ea43e191fa26721eac28f19990f2614282e31a010f1e3998da68093081402443bf85ba19321dbc32718120f220d6c2af03590ed624286cc805f121401743b190be2dd2159c2b316550ebe59484fd0e7214821d5c5f905ba05c413486d6874f0d9c44543a39656288c41687d310be21bc5c440db83160d0402980db12b10e765958aed0f1d0e6e4dd899e872f0cf4083434d9d8e2f32199c3d31cf10cc62f9810e865b21dc31c42ef8fa620aa036c3d3007601b215dc3af08fe0c72159c2b504a10a1668f8b2a84f30fdc083422f8652119c48e41db896e041a0ebc9bb133d002e14d800a838b0b2c42181da825f04bc62641b98436117c71041b79e16203c17780b0835b0ae44fa419f81ae23820c4cca911a22ca20b7c57b1b51053e13c8e948253172479640e7965618ac0d680db0545030e5b78b4c81633cc40eb40ad9e1a0bba046c52d1c7d021e3b3889d13fa28f203bc5c905d901c6398877e800302c40c48b2b00ee0004038818916560b7415d818b14c101c64988bed133e026c2fe84d3136a01c4484808d13f5000603b80b103122cac15d818b1262206465e89cd140a27bc4ba84d3007a021c1a1854d000223d2043cf39016201dc40c8cbd03122cac15d818b139a27bc11782851ca61b7c3f3803d018232fc37a897509a638fc7648b1d17da0acc750893115923c1c16e82091b6e350418d89d3066636346528e110b92039c0568d2f0fda37341f783071c8e053c0618bf305da0afc12282990f363cc466a8f17114628943ac812914d101de0588ac903122cac16e816f1606021c010801908fa026c03b84d11ac612cc0b58b7282df0624595816f05ba062c18d8acf043626041a181b882df3a3419686df0662394c058822f0fce149c0c48b2b1c7e3ce42e48ac916060acc78382bb036e0b740c58171038a134403b819f067a0c442428523148e07fc0b741c590ca2d5a0dbcf17036e2f340e28a771bb6284c22641b79a5e2a5436f8e531656062c6db829f036e2cac16e8a60836f214476481b686671df452b432d86623ce4159818916560b740c5899319be193c18d821b07ce08cc19680b11592289455d432d9e2e3b240588181056629d4442873d1a82394c5648b031b1617247508e8d1e0e062459582bb031608246db88b71576267c4e68a13137603046198ddb195632fc2ce8d2f053e1c04028871f0b460e5c196829b02ea392449786831c0a263c3ef85f506650cc60c48b2b05ba062c6a78c79063615d424184d1062207fa159c0b115922acc65e8c12852b29dc32842858162062459582bb031622dc69989cc83bb3cc47858f1b03ad06de5bb81b683af0bb468c403f840a0b9401f41b79d4211fc0db41c595922aca000c0b1159229dc3b98a0d1c662acc3e687cb03122cac16e8a470626321475985fd142629a453586150c42157c2a6879507c225dc0008d7d14921aac4a1833d079e0a120ddc2e510d506de3f6833081730a6412240b1816216fc0c48b2b05762812058c1891656071431480b10172062c15d82dd0e2226744ed8adb036e0804278820500b106de06482dd007a) (ReplayFast.packedGroup 6 0x26fc28d8d2f0be6105c119820f09c60d0400583990fbe11fc750858707ee176c71f8daf0902095475483b905760ce4115801b0c62099c2e68d61059608e417188b3011e1d3c5568aa70f3230b444a86390866060c08d40418be622bc2718233068212fc002841707ee176c5948a9313be31e43b7815912c2135c787855b0ea2194c32b80a7087a010411588b3011e10cc5568db90c71127623a8027042a0e542df849b83da1ed42534475800a15ec65487011aee0a6c0908d8b197e2ca4515802d125236a46db8c991656109c1478ccd0b3a1b7c11884751ca626244df851b00160e643ef847f1d42161c7648bf3077210e40eb8daf09023aa45da85f3082e2ca47838077068e06a429d8c0901d20f1478b447595262ca45c7849b14c631e40c8829287b70d0425f83f311da38bc2a84339800a176c2cc8333878a0cca157caeb08422a4c534899b17f6280458440b391da02ca0f5cac715661f6c68584e883672ca44da8231133d043e5d782eb11da0fec277805516b612dc763857f0b2607ac325849d097a0bca035c06b07b6043a0accb29136a1552086c05516560b7419c8629068213ac06b806b1bd611d438984c5078606cc15783d3021a05645e5433186820cc223ac595179910b65fb8bf31d520b6a213cd41031104be6548d410691043e02a834105d617cc496825911da043c325857f025e0bca1f8c4eb06820bac2f988ed021e105c2ca822f1dcd0e1e62e87db102a0a22199cf0706650d3e66a831d0a750cce1a38f170a75097e7548bb501710016002825f09b50bce1e9803b1b810ac66c58d2f041219ba12fc0030009027649d809c81230c7c18c8091042d082e66a8bb50a7505564df851a82831dcc594884f02f205ec33f873305c210cc4d784d3011e055451f8a410a020d3c0a085a70c6500160028c2483eb394c783847f1d4238fc4a58bf71d52095466a853b176a08c4764414d8a260bca086c3fb021a05940ac820b16ae07d42ca8940821b0fec0b2810d04bd033e27780cf12e6121418f833308e90016595800517a2053431489db133909d659489b50b960fc20c0c485179a0d6c251414d96560b74142409d87de2fcc2f6405197ca085a002cb2b031601440028071959229d404e80710596296c0c040519656062c00282dd00a1027659489bb124a2462028c5f31652264c778864f02c6029c6ab84cc800b01440028a771bb629a45098c84800b0144595818b07ee17cc00282dd14ee376c523833d10ca316c2ca8a6880a338fc6db8ca90e022ca4697820906ba21446c682311d922d34746805117e6146c2b083071a82047a028cdb719521c04697835d08ae38fc4288d8d0f8611fc7508b2900a208c45a68e8d09221b7c764820916561fe404e8c850bfa05340518197164218ea0a6cca7174e0c1c7298c55017102766548d2f06ba36dc1048d41023e0c1c59582dd02c61c0422b8e3f10a236343e1847f1d422ca40288231169a3a342488ec90ff2062c6c5809d0a7a17d204ece8d1d921b7c1048ca9165232fc515866f0589014659486df04623b246db8ca90e0234bc1ae88511b1a082471f8d8b1456027465f80510de605345f9851b137e19dc6a0866e829b053404ecb2b057a17cc1fb818b0d1234440cb8145167a25cc2f2821700760f4c23b847b0562187404e8b37085a109c1c3414d965608c413a814d1d1a3b246db8ca90e0234bc1ae84571c7e21446c687c30dbe3a8423f8e53194a161c3fc8b29145608246c58cbf00a2252c5fb8ea9176a35043378daf035201da0a6c3f70be60014594818b05ba1b1c56689b517fe03a460489d113c2331443285e317fa058c62d83c50ca605342ba8eca84eb2cac5948231169a31e40c58293093504a623f8bb50352168409482748a773c1c2e485c080ef02b478385c900ee14ea2d1c51b04a90bb625f82ec828b0fdc2f9814485db134c4cf40b99e0e17241768347017114ee2d1859f0a750b6e5da83b9057f36c440382bf048a0a642e485a285a319dc45042118422318c16842c59e0e3a842ce8dbb0a4e0fbc1628ea917ee19dc4c48e3f1ca629d463c42c58b923c1c75082c517e60bb42fa82bf1e2e091408882991a2a0b6c2d145f59e0e17242f6ccd505da02e22f2c689124d02e615f85a30171178e5398ad88baf2ca41a08b4c8ba7167c796405180a200b418380031b6d17064a485af9e5a09d640382750b5d16ee7468bf68b6b11fc10845918f2238da0d0cad7034105a602b8168844f16041138b388ab721942c7858d0baa015c2ad458b9656339a17bc58f05ed04d601685d68207163c1938b291c5e04d408184f1079a25b4083453b8b163cb42c882448207163c1938b291c5e17fc29d845f12da014c08145af8b22162c122440b936a325a0c9c193042d0f8e23f81ce870b25f40b743378de615844df8e8d129626d46798e52861b350410483e285ef013408242ef866e0e1472482f68593133c164830c812b102c04a41bb85de2caa0cec19d0375064e0c9898286931c041a445a58dea201213acf3304e90a8679882a08a673cc429945a39e6209d22d0cf0d1e35167e785880e8b3b39243ea45919e72352a15fcf39057d162e79c879c85a31f9416845278a4e0b422c3ce110fd9161670887ee84231f943f741e183c20842281c5031d2d12066988e9688df11bc24042b18562)) (q (ReplayFast.packedGroup 6 0x10448d8f1718f22584787805b0be901ae020806b12363c5c2fa40a793263bc454086b303220c7c0b5855280b717cc6fc4041800a15ec65487011aee0a6c0908d8b165232fc515802d125236a4213828f1696016c053804101fa29dc751823081fb3b240eb86df17e638fc19b851a8083029c02d80051aee362c6548cbf165228ac01689290af6109c1478b4b0e020a6c0908da902d20824697805b000a35dc6c58ca9197e2ca4515802d125215ec0208427051e2d2c380829b024236a407e8e530dbe38140c18a751a8212ac4c489bf0a3609545fb84811d1a1e0c40c881b1b69060e0028d771b1632a465f8b29145600b4494857b084e0a3c5a58701053604846d480fd1ca6381436f82091a5e016c71f894b137e146c12a84811b5e35042cb416984623b245f9851b011a3a3436f89ef1c7e0cda053c05b000a35dc6c58ca9197e2ca4515802d125215ec0208427051e2d2c380829b024236a43568b591c7e3a342b081691a9e05547298db70dbe252c6668bf71b5e029a0b4c0051aee362c6548cbf165228ac01689290af60104213828f16961ab471f8701053604846d48b591d1a158402d8169041234bc0028d771b1632a465f8b29145600b4494857b0082109c1478b4b0d5a38fc380829b024236a45ac8e8d0ac2016c6a082af095636bc16880a682d336dc1188ccd1d920b4426040fd841234bc02d80051aee362c6548cbf165228ac01689290af6109c1478b4b0e020a6c0908da90ede2e3c71f8d411d1a12ac2b082d10b45016e002857b19521c046bb829b0242362c65f8b29145600b44948da900160e640208427051e2d2c3ef80fd1a9e394c36f8e0500b605a43568b591c7e3a344a5856117ee060a0b4c05b000a35dc6c58ca9197e2ca4515802d125215ec213828f16961c0414d81211b5203f46a78e531c0a1b7c2c582dd00160e643ef811107721fe428d8ec91b7626fc1a084e31d1a252c6848e3f132a101a02dc005008203f46a786df1ca62ca46bb8d8b195232fc515802d125215ec213828f1696016c3568b591c7e3a344a58bf702aa36dc1188ccd1d9236bc3c484f70171055653b8ea280b7001402080fd1a9e1b7c7298b291aee362c6548cbf145600b4494857b084e0a3c5a58ea108fe02e40aa804101fa353c2c5843902d2163c02d41699e2e17d20aacec903ae2ed471f8ea912962fdc7468b4c81fb00142bd8ca90e0235dc14d81211b1632fc5948a2b005a24a46d4800b07320104213828f16961f7c697820901fa05543568b591c7e3a346a086f30ac212ac33b82d1030505560b480fd000a15ec65487011aee0a6c0908d8b197e2ca4515802d125236a400583990082109c1478b4b0fbe1b7c0f580fd0dbe082469780050af632a43808d77053604846c58cbf165228ac01689291b52002c1cc8427051e2d2c3ef876f1ca6350470284ab022226240aa83b883d738fc37981110772146c6dd89bf1d1a252c0f58e52830716d424183b882d303f4002857b19521c046bb829b0242362c65f8b29145600b44948da900160e640208427051e2d2c3ef8db704623334764859d0ff204443568b591c7e3a3433b808d0b690446750847f0dbe161a07ec2091a5e00146bb8d8b195232fc5948a2b005a24a42bd8041084e0a3c5a581111df63a2c07e89db0d5a2d6471f8bfb0afa0e444ce8e8d1352350456589af095607441578b391b5e0b4464180dd1ca6216c60387890dbe02e439481830ade029429c8db508da23dc372808f03160ad42568e63087a204c1da40fd841234bc0028d771b1632a465f8b29145600b4494857b0082109c1478b4b1d4211fc0b48041041e138c119834102e2163c2fc832717c226644578e2b0142061c29181ed11ae063407e420f9e2e17d20b4cec9022e38fc5a68e8d02d23aa45da80b8822308c45ae800504623b246bb8d8b084e0a3c2bd8db7199a2cac09386df03160b74002857b19521c046bb829b0242362c65f8b29145600b44948da900160e640208427051e2d2c3ef85f5058a3c5c746858f02220efc5c780e9079a0eda0b4c2d11a82165a05dc02d12522d2c71f8ccd05a2373c24440a78f12120c2834041814e010453b8ea2808301044ed899d000a08246978b29008226b471f857b19521c046bb829b0242362c65f8a2b005a24a46d48427051e2d2c37986df13b6083c7468dbb00160e643e184970176001402082a90682176c2cc80a71652276c1c88efb135a1c64549828918f203b434789611222155426b8f0f135e35ec10d822704561f6c41186ff121d02ee6668dcf1ca6350416887890cd215bc1f184831c020ee478383470a763c5c2f8832d02d202ea196c0050bb616641a084e30665083e59489b51351056649d84830d9216ea053c0410462304a020c0411d9200142bd8ca90e0235dc14d81211b1632fc5948a2b005a24a46d4800b0732109c1478b4b0fbe11fc75086df093a36d4666859d0b0e045c4e3858b1c7e36bc7298d2f1a820cdc33b8481041219ac28d82551d520ee45da80768083138c119849d08ea0fdc2f980051652162c4578041014e29d424689931de226540c8864f066216346ab8de91ac20b8c02b822b11de046c19684b0814f001423a849d1a8215ec65487011aee0a6c0908d8b197e2ca4515802d125236a4213828f169636d4666859d0dbe162c0208e531312) (ReplayFast.packedGroup 6 0x161c1fb85db02160164594828b005e0e4c53b88c90f461e9413a410b9d1a01844c783fb0a36033c7648bf3077200142ed8b2907ee01841fd80cf1d923a346a78e5308fe1b7c75081d71c7e252c5fb8ea9176a36c429d40cf87ee176c25f8551009a0d32035cb291699016623f86df1d4232a438080051aee0a6c65f8b29145600b44a2800b1a5e029c729810d1d1a033c6da8d8d05ea1254035830d03a6263c5fb84910a363aa412a83b90216043474680a71ca62ca46548d2f000a32fc51580cf1b6a12543808d77053600b44a28d8d131e146c750847f00160bd40e984910dbe01ac5fb825507723aa418684e300b23c1c3c3834e82173b245da81171b6236bc09440cf821a3a3406780a71ca632a45948a2b197e00146bb8d2f03fa11fc7508701053600b44a2800b02163b2424a8da506be0e640e9898f0922146c5f983b902163b247468b2908fe1b7c75081171c7e252c5fb8ea9176a36c429d410d819e00bc61d40599b5e265471780588217009c08040cf99521c040028d77053632fc5948a2b005a25146db8d8d014e394c6978495019e3a344c7851b00160bd40e9847f1d421b7c7028587021632a438080051aee0a6c65f8b29145600b44a28db71b1a029c7298495019e3a344c7851b0bb60fdc00582f503a611fc75086df1c0a161c25f85511e0e0e040fa89951c5d042e7648bf307720c344c48bf71d522ed46d8853a819f029c59489b516560af400285db13522d34080862904b20a141738d991da231046b4815b189e2192053c3f70bb6029c1538c790ede033a07ec76f18f20a9c067c5751d22336c08340a796522e3a035cb29195234bc0028cbf14561254186898880832cac0c5804080c7176c15380499d22041a020c3c9029a310a017c02f008201240aa843916550106020834113b62672020c041009201ac6a78055000a00bc5fd8acb02aa2cac57582eb09de12dc5aa8063014e0f4c2fb864a80d7012453b806b1d4502ee17584ef0be6101a035c04116560d4c0248a7705d6060459584390be601aa053c1ad1dd501ae0248d4f005e2bac0208baf07f6018e02a84ef1d8e08bc73c4049809200140178aeb00c601ac020804909de246c0178aeb0bb617cc1fb8d11125a32cc1f8810f02e6175c242849f133a020c4b3844108aa2a02035cbfb15961664609804105d623b41fd84ef00aa00bc1a08ee71d8e08ba031c0050082246c78b804908fe1b7c65487011aee0a6c090800b0af6362c697835d125236a41cc81d31ca600bc5948db70462326457f8ec91c0a38fc4a589bf0b0a018c5ac8e8d17ee120c5f983b90be9018e17588ed014617cc68880fc809300bc0208de504620e1c20082eb097e0fcc48d80a31d220cac0b9825708b2196c0c6804916e500be0358a771d460014020806b1a9e162c36f8e530af632a43808d77053604846c5812f125236a40178db7193238140d98e8d11b6146c5f982551d922fdc25f834107e6215c4a580631c7d01ae002857b19521c046bb829b0242362c09789291b5200bc594806b1ca61b7c05d8005005e35dc6c5812f125215ec6548701053604846d4806b1ca61b7c0538d2f00820d04067825909de10fc0ad804303da0c7c089847d1309033e6da8c99019e01040518d090dd6043c48440cf9c0a3a346dd851b04aa2fdc4c4850d199902ee7648b4d022e2fcc71f8e8d0a61029e2bd8db7046232647648e0517e6146c6dd89bf1d1a252c4f78e3e80d734bc002857b19521c046bb829b0242362c09789291b5200bc594876f1c7e14345a586f300d601044aa8a9318f22584787891b05d60fcc059406b9d922d345f98e8d036a146a017c06b14ee3a8c020806b1a9e2ca4002858b05d623b432e802f0dbe32a43808d7705360484005857b1b1635041a489291b520e640e98e5312363c5c23f8ea11b6e32647028111014e01ac6a78e53000a15ec65487011aee0a6c0908d8b1a820d244948da91b6e3264702800b0732074c08880410b161b7c48d8f17097e0d041f9810d10ae018c71f894b137e146c1dc85f4814f3b240eb87f91c7e252c15f8bb51d52029c5fb402f814617cc6888689028a033c01740a79d1a06ca035c06b1d9232a438080051aee0a6c090800b0af6362c697835d125236a41cc804112363c5c23f8ea11652029c72981d30dbe02ec08b8b4d1c7e3a346528dbb039e1fe415f8bb50a1a053c75440bb8082029c2778b2900aa1b7c6548701000a35dc14d8121001615ec6c58d2f06ba24a46d4839903a6394c0358ec90412246c78b80a308fe3a8417585c90be60fdc688892d196623b46b0894705e603f408b810f1c7e2d342428ca51d1a197410a85871a8214346da810b0ff209c405d85a11b6216ba07ecb2b019e0aca053c06b1d9232a438080051aee0a6c090800b0af6362c697835d125236a41cc804112363c5c63c876f12c23c3c71f850d0f862d2c37981110ff217d405185f307ee35844aa406b8082139c175806b014e38fa035c0fd0dbe32a438080051aee0a6c090800b0af6362c697835d125236a41cc81d31ca601ac23f8ea1194a161c1dc851b137e252c2868b4a81fb01ac002823107e632a43808d7705360484005857b1b1634bc1ae89291b520e640208c790ede03b44b08f0f1c7e143402d87c316961bcc08883b90a3615847468ac71a1607a2035c06b07e6)))) (q (q (ReplayFast.packedGroup 6 0x2f340eb84a5133e165471f844512963c1c02681f917ee0f047548a09041502d603a8d67090901ee2ed8207040a080c43284451d2226842648957198901d62ed8083184622c41b083a680932ca41fb802f1a9e2e3c63c82890aea064441685db054e3c3c31680488087263c4a5852717ee3aa41698e0705b5002602180090075010e004801b800a3384595400d8046006c006403b9652008c00f802f0fba049c0ae88650745003617585f301463942004c02f165200240068a7708320b940218aed1a9e2aec55880550fae2f34277835b0f761654540803b03e60ca40b9874b13fa28d2022c5db07ee076a021c009000a0034594802f08320b9402a82b50316176c53b804305e6198c09889951cfe336c3d287a9039a328c219404380122ca4017800d0832353c02a8d170bb60fdc277807503b50036017800d0e062ca40048055008a01ec3b4804307a6336c27783c30b2a135a021c00909de01140048055096e010c006802f016a09e203dc0450086002402a8005005e003405a84eb07fe01841fd83c3132a00242758055008a0014017800d016a010c1ff806107f60f0c2ca80c70436336c26b4045808601ec002802f001a02d454983f71a8e379426b84bf19b635ec030821a80872ca4006802f000a01ec36d843717463bc402289b50012103402a80b5096e033c46e84bf07ee117c10d8089088e0c3c4098042819f0c54717407b805e003405a800907ee01ac02a84ef096e01ec006802f187501ee08383d31c5e3b1c4ca8cdb09ad01ae1fb802f016a2a4c77484d7032222c403d8d1700d6035a03dc07b08be14a45398ee901da2a4c594802f136a229c59389a9050e1f3c52189dd139e1af43878041014a1404505846a80f7041c222897906221a9c08a89a0801b002459582b5001a0b940c58a61182500360068ca90e0200146bb829b1a5e0d744a28db71b1a05d40e98e53001200bc750847f0412245478b807b12623a3424880cf066a0022067cec91a82047c053898f0a362fcc1dc85f480f713bc02a84b716560b9432e81970bb60af414283f70c3a366473c831f042e01ec4f5400d800a2cac00480cf01b6062c63c876f0aea3c3c00685db1a2e0fdc030899f0436134c732400d9bca003206dc0cf1d1a32a438080051aee0a6c697835d128a36dc6c6817516560024750865d08fe08243b78e3f0f860cd42488ec901ae350408f80a70ac2146c5f983b9007e3c5c2fa403f807e0fd41bd40d789de062c63c8f0f005e176c1fb82931486041c08a89a0819f2cac004802f1262067c59489b519e5029e4be87ac80eb2ca45a6406b96521c1a022cb29005e258c5498a6280832cac42c88390e7d00ee02a8c470a6e0c82006c02f0012035c15a8a2d04a1002601780450dba2bd4594800900822cac15a839313b62aec2be89a90076304a004c00900d6176c022800d1e2e37946f8858f07ee191a004c06b097e00242ed800d1e2e138c73383c480d70114594840a80130114004405983223c3a022c00d1e2e32a438080051aee0a6c65f8b29145600b44a2802f00163a840228a7700b22bb43ee84231b6e363417a89311a9e15147468e5303a62aec558858f1c0a263c23f86df15961f5c71785870a3629a43dd845f1452054c3a58dfb062638fc3528f0712963b241f780a680b3003478b858f008a17bc6a78e2f064e0164022800d1e2e17bc6a78327165201ac604840900ea0f1202cc5db07ee117c067844512f6268a022cea1001a3c5c6548701000a35dc14d8cbf165228ac0168945005e002c69781fd00b224c4746839d08fe1b7c24a8da503160d7c78383990fbe124404a8ec9011a0fbc28d8bf301722ed47548bf701b6003478b876f18f20a9c2ba8f0f1af6011206dce53129638fc08b40958b1e0c9c25f83f301b618fc2718e2b00ea022423e80950a5614d46b18192814f2fdc5f9825e80b32ca402c800d1e2e17bc0538b4d0bb60fdc20185150b1e040c717839680b310240068f170bde138c49e80a70789003602c800d01fa04040178a7713b6353c4e58a69182626a4565859507e6191a080c0fd126200ba07ec0591826003402c8b291bb2033a006c059001a0104609800d005e016436e8b2916560ad41c989db139615f401d89a8808300bc3d3403b935e062c53082e30e521cd41298c82801b016460980590076003402c403b805e22a4594802f10be0ffc25f85db0dba15444ed8e710eba1ce4179400d800a176c1ff8b2b008201841fd84bf16521544080803b0d5a03641c7830f00190106594840a80132ca40178009165200bc5498af5165618a42a3804080b332a438080051aee0a6c65f8b29145600b44a2802f00163a8402c847f01fa29dc3ee8db71b1a0bd408583f3097e00bc02c80fd14ee24c463c89cb159615445e685951c5d042e764806b18f23a340eb85451ca6074c2488e3f131e1b7c4a5851b085903f602c8b29145632fc0028ca91a5e042c74680fd1ca6043402c802f04621e9a086c4951d9232a45948a2b197e00146bb81fd08fe3a84380829b005a25140058da506be0e643ef898f0922146c5f983b90be903f64e383f3021600bc07e80b50461042e02c8931005d033e1fb85db097e15441e980ce80b332a438080051aee0a6c65f8b29145600b44a2805919ce36dc6c6854500160bd43ef847f1d421b7c6a78e531c0a) (q (ReplayFast.packedGroup 6 0x2fe464882230a16223418588ba80932bb41dd8087156d01160028b2909961854315862105ba15b43098009004a3c5c28883bf18f6157c140404380062caa020c2dd02c60014567845f0b12063c05187a1009e13bc31d809108e100ee5da802f9e2e00966d88f070b920772004c0050012005200dc005031e17646fb8eaa8013001400d802f0bb600ec004801b000a009428b8519177a10c201dccb1068613bc2c483191c5e09e400f80050686063c1758afc804b00ec017800900362ef4012403b86860012012c5db07ee17442f5838d000a2cac4af81a301a611345c582b90076158c2bc8025168100ee1fb85db000a159431a802584e6137c26489871d22010a004c02f07ee176c00d80050c260d440c7800300c20024658834309de01542ec8319008a2c7c28c88651d560ddc1b98035111637f2004c025001100be00d800500120d4461d401b805e2ca4004841900760124594802f00121064002803b034626d45db801b165226d45db8a7713fe123c020404980c62ca420c80050a2e146462083f70bb60d0c2c48e2f034616e402d8b29083200141fb85db06861624717839314ee05e40bd867f0e6626742788cc500de01244de814119c1016e02d84f1198a01bc6128ce080b72ca420c83f70bb62684222805b0da62594398872b05c6306a031c3f70bb600141a185891c5e13540d18b290ac60e343ee85650ad211344fa8b3704e62d6c26e84c900a616b4021405d87ee176c00283430b1238bc13c8c23079a0c64188808316b6014c5fa405b94ee22e46ed8ce080932ea41708355011e0b2c58b404395c6058413c401b800a146428b8a77165227fc00d845d189101060028589165210640d183430ac615a4003844d136a1354211837107ee26a45cc838d13ea263201dc0051652106420d8b2913be0f1c549839315da3484621885d092626a414a89130a1100be004802f0b6216e42e180050ada184c416862f004a00ec0028c3b059e006a01dc279088a117c18c825909f900be2ec8004804b00142b6861316522e3c1fb882d0c5e018a00dcb29169900260028b290be6002448d8d6d125a32cc0b980250076377c1fb8517005e0d0c2c489a700362a1405d83290f2203c455683e1146500be1fb80050be635b449680250006099405182eb04d6105c3e88613005e15b4164845f1a5635842648b410eaa13cc6178125189900ee00280090be635b44968025007500fe0d18dc280772ca400280e900762ca4002870707ee016c5de86128077162405d40258be6285c2188225081e145c2e8401b814600140d58353084a0512004c5f30036105c0128ddf001200ec5de8b2a807700141a185891c5e2cac59485db0a9216446f383db0d821572004cca9165228ac65f802d0e0236d422b877514ae36342bd8d8b1656000c6bb892919321f7c7508e8d08fe1244002851d1e2e17247838d2f041200bc25f8ec9011a0fbc36f851b10020a9c6a08bf31ca60bbc3c18cd517ee06a4244859f06120022017c005031e15b430983f70bb63a442a788650dc604ca012c01b165600140038b29000a0d0c0c7856d0c2617cc20b8025171e2ca2012c5890bb230242d685170b863584432821b01420094091401b800a003616e84670d1500261b285430a660daa002c00500120d046094005801a00bc3d38b2b03162cac017800d15da002400d865d05ca12140028bcd11920674297879515760eec194803b13fa1d2a002c00916560014017800d1262006c32e848506823b2436f8ca90e0235dc14d812f128a36dc6c6817508fe3a847468d2f056a08240ad836f1c7e1f0c0208009005e003432e805505ca2bb41d98c7903e600fc0b9853f13ee2aea020ce53122a3c5c0218d41023e029a00dc00906823b2436f8ca90e0200146bb829b001a04bc4a28db71b1a05d4017893108fe3a847468b29197e109c515846f0fbe0234248851b17e60ee400d8d4f03ae394c71f894b17ee3aa45da80b8803700241a0801b1ca62e9a00dcd2f000a00bc006893119521c046bb829b025e25146db8d8d165200241a08e8d197e109c515846f011a146c23f8ea102ea1f7c2488ec917e60ee436f80b9176a3aa45fb830d1311003600d8009165200bc0e8800d06822cac4bf87d3133a01042c084488037006c0cf800d13b6267201dcbc9146a05cc610400d80122ca41a08117165200bc01d8419000a006c5958009001a01247298db519521c046bb829b025e25146c68d2f1a82047c10480a71d1a263c28d81750fbe381408883411d922fcc1dc89151e2e1b7c23f8ea11c7e252c5fb8ea9176a36c429d4049805e00ec5958c3a801b0034035403b8092006c002865d07ee176c00482b5057a018419f84851702056c60a803b00ba2f342ca852f18620c641f2405d982a23545c4805d01f20d841b385711d0100ee174861d007501760ea805d06c60da4109404987ee006c2778005056a176c32e8009090a056c11b8435163500ee17880271c39006e00483410036276c4ce401b800a00242eb85db06820fdc017882d00c2006c67387d310be087401d8075090a056c5c4886500f6133c748401b800a002459480490bae176c1fb806108fe3a341a08ec9172e1b7c72984271d4232a43808d77053628ac65f802d128a2cac6db82bd02ea36343f384910036062c237898f0a362fcc1dc807b016a) (ReplayFast.packedGroup 6 0xc5158db50a8a35dc1048d4103121efc4c48bf71d5232a43808cbf005a1dd44a28d8d131e146c12a81750fce381408883b908fe063c2c483431c5e09640f78f17004a0c743c38daf137616441d7813a808b3b245da83470162167c0d4839b1b5d00ee0058e5300122cac01d89311d1a36dc6548701197e2ca4515802d0eea13ec6bb89451b1a15144c7851b008a3b245f9847f1d421b7c0ba87e709223c1c1c08ce1009226ec4cf40498012002c23f80050b1201041a186df1ca63a8471f894b17ee3aa45da80251e2e27641d5804e808b2cac02d8004807708c4764800b1ca62cac0318e8d1b6e32a43808cbf165228ac0168775024236341048d4103120c1c4c7851b17e63c1c23f8ea10dbe115c3f3849107de001415a8a170c2a188421c8d8b0012063c2e483430076010453b8b2b05ba002400580050b120d0c7178ddb148e0cf4022403b9aee11443df803a808300140058589068638bc2b6806b001220b43178aed126201043e9885f19da1a1c083844500920f3418c8753134101065958005056a285c30a86210012002c729834300d624c47468ca91a5e2ca45158cbf09f635dc0fe8701005a1dd40f0816f1b6e12544c7851b00de3b245f98ea108fe207c1cc81d309223c1c1c0856d182217240c786df061a369401dc98900822fdc0b38ea9007501be002800b0b120d0c717856d1656304422f818f09c609640fb83f3097e18ac10d865b01ca1a2c24c8d69089a0b9c4fa81e70a0901ae0358ec90016394c2bd8ca9197e2ca46978ca71456362c09a806f000635dc2878b4b0e0200b43ba81e10412211c7028f07103e0e640e9811107de01c4746898f0a362fcc00485c908fe1b7c75080751b6a1efc4c48bf71a823aa41068bb5035206da03ac005004e119c10a8557093501c65a68b2880df01ac764800b1ca62ca46548d2f194e32fc515802d041236dc18387010eea07844238b2b00c63a344c7851b17e63c1c40f839903a6381408883ef001210e42e48d8b08fe00141a186df1d4201bc0358ec90016394c5948ca91a5e329c65f8a2b005a08246db83070e021dd40f088471656018c746898f0a362fcc783881f0732074c702811107de001400484390b92362c0c780710082350409c406f9aee143c3df8041131226ec2668bf70eca3aa427f803a80d72ca45158cbf19521c0401687751a5e078440f8ca70412211c1cc800b03a6394c00284a1060e381408886df0462000c1ea8989137e146c78383811b1635dc004857b08fe3a847458d4103de1e0c78b84811d520954012831d05761e1c71f8e8d14ea1bdc4448473158e0bec68681cb14820372031c005001616241a18b2905ba342476a405b8ab208c2020cf071d1a11fc2bd80050ada002c1a186df1ca600247508e3f1d8a252c22f8bf71d522ed41a3802501623c5c2cf8b61032a06a46d78ccd11ee085410b803503362d141cf83fb01362e1a005c04100120e740208b2b177a002a027c3fb038d002e654870116520024020851f1aee0a6c090800b1b6a36341cc857b1b163a84697835d125232643ef805b1d1a11fc248804f12363c5c0318ec90a1a33342ce81b512762fcc1dc86c11c7e0b447548bb50049018e02782eb00b6001430984bf138a18fc47689f108be086c0b5865b0605013e654870116520024020851f1aee0a6c090800b1b6a36341cc857b1b1634bc1ae892919321f7c750805b1d1a11fc24882090b9232fc6538a2b0f7e16740da893b00c6016c23f8ea1008236d465487011652002428f8d77053604846c6857b1b1634bc1ae892919323a341048ca70f7e16740da893b145632fc00583990fbe124400286130ada2cac05f84bf03ee18fc2ee8f07070201ac115862f0582013c3ed88ed05c63504177806f13be0294474854b0d2e18e4258889080df24242fc85e71e2e0fac5fb8ea904aa009418e87871b9e38fc41b8e8680d70014309805b097e18fc2ee83f313be2ca40208b2b0aa2117c10d8acb16be303c114809b03720c4c20b85fd0bf20c8c3ec87db17aa1a5c39382e3104622b41de869880c73b242968bf31c7e0ee41688ea9176a018c6e781a880c70be405682a1048a0a641b28f070ba5013e16588b311d90126002856d0c2612fc67688ef0c5e1542022c8f3190901060208049177a0024024804515da1f4c558404599521c045948a2b197e00b43ba8049000635dc4a2881f1a5e07f4104816f0732013c002847f1d1a009c7838ea11b1615ec2ac83950a1e3b242968b4b1c7e1f7c04684910a360fbc5f98045176a3aa41688d410955013e0138005165205b41ca40498012013c0248b29009e277c1e3800912620a9c5d3812715da00141a180950c7e018a027c005009e18ac5d3404f93be01ac037800503460b742c484ed142e0ae41ec8a93174e0a9c271804f07e6196c0598c4102d6392a037cb29000a2b1c037406b88fe36dc6548701165228ac65f802d0eea04846c682dd08ae00140d18f071d4234bc10482310d1601ac65383071d9214b474687df1c7e0234248851b07de2fcc0228bb51d520b446a082b080df26d45db8a1909c237fc624406b800a2ca434580c3055501265768b29152618243308049156222443bc87f70349018e0028613024e2a4c10d82291885016e5948b8e809f00140d1862b05ba0a8c06c8a6101ce14442c183ab02e2))) (q (q (ReplayFast.packedGroup 6 0x35e069805507e60234067800b10620b1c04581f7098602fc1a084e30466035c02685dd01a9035e2c4808d0a0a08f4136899081ab08fc305815b08be0c9410b80fb181d034e02a800b058e063c1bf8ac70466035400c8205000e034a06ac00b011a015406a82c7011605747168ad5180503566848d5681a7221c068c2c7031e18bc66040cf86b2002a04fc08d0436021404f8acb1575015602a800b011a0b1c010800b007a131c2b68359011a0b1c0c780cf001600f42b682c701a21ab412040d1831e21940ef815d159e086a067c879019e002c263803d10f215b41ab82c7079a022c0a48b010616122a067c86503be2d240ae821707f60a0a02acacb0bb62fea010c019003e0084042400b9652000c004834b0ada002c575818f04621a3455d8acb097e1664067858900aa16240c7856d035e1a842588d7b110621945a883a50b1901560688589069613ac08c8b1f00aa0bac1e981be81a3276c64085771af6177410d88650cae08ac0b28187148e07ec2c682e300ae226c38581c304b622642928a5f1475033e0c782b50c560ab2005c00d0c4a002a063c03d04820004163856d031e077c4f6886480bf188409e84f100bd0276617809c8187308c05dc58901bd02d62098290816730fc096860e8163177c11d8147088102be096875e815b0c641eb875281570adc1be40a39576027e2fe8aed082d018e0468d77197e16944948062813b18040ec405f856e017c5b5409b801a37940014095800a022c2ed83f714d23c3c611407b8aea01ea006c8bf000a18a4006409395da1e3a048ce8917f5023e2ba800519ce00f4225408d80020022043c0870012000c36e80050b122ca442f87d315da063c44d8ced1a0620cc2cd808d051a1962046c79111a9021e3e9800101162bb467687d310be021c133815d0469021e16582b70e7d01f62ba8a7500f729dc01e800e80eb38fc36f80990fcd016e19785a5128a36346db8ce71a5e082402d407188fe3a84729898f1b120102037c827194901ae26883111d22191463b406383ca326202dcdcd070901461ae8929000235da024c19119bd00ee0c88a6480270334721400f87160fec0ae8ac1036208fa005c00b01ee0012005c00b1652000c01d400b800a0d2c25f83ff00162f4c06a80d10c061762005c00500162cac0018b29001e0ec442f8a5f1bd9003e59480030d5a00242ed83ff097e00141a5800f0c2615b42cc854f1cca006c10d400f96522cac00285890bb616441ed400b80062cac38c8aeb165207246dc83ad121e216c5208a3f16523bec48985b28013012400280091656189c15a8a048013012400280090c4a003a004c009001600142b68049068619c428b851900a2003e0028b290ed23b14004800b00aa16242b682290686267c175800f037d002e0bf817702fa2ca4001846509f2000c59489db0da900260048049000a0052004c009000a01242ec85190a2e2ca41a1856d05be004c035809f00b6001452f8a590f322ca4005856d00920d0c00189db0e32055c12489ad05da01444d78c070a022f1c5ee831302e60e2401a821704420a1c37f889f038201f463f8aa880b70014567818f165206f418d80490bb20d0c2b682df00262ca404f8bcf0f8e018c41e870b10aa012400285190a2e15b41a1800307ee0bb46bd821b00b60c4c10c821f04fa085c339809311722f1c5298bdd02e60984749406b88d2000a031c003165223c4374405b871202ac64380350b52085c0498b9280a30ffc4d3404f80060cec594404997a2000a022c98f0d6236ea021c4f700590106248809c807f262436f8bf68077276c5c6402d9d4211fc2544025856a0664449868a801f134c6bd400b90a60682004cb290006276c5c6400380060024595800f15da1f4c3438005001616241a18e2f09de16b44548ced020e0154594856d031e08040ae81c515c90026002800f0016000c02a82e51c4613bc1a18a2106521a4c57680091466197418f8197056a085c0ad8c15004a0014005800309de0d0c58f86210c2a09fa012c0af0bb10026007800909f5003e0058005000613bc1a18b1f004a28842c485ad1c5e003c595800705d634ac47685f708c2086c08385210256178412e400f800a002c2c483431c5e000c27785ad0bba028c1758b1f07a2288418f81a30b8e197421c8d2b16aa2f940168217043611840d68973001e0224290803f06e60de40958142804b3a8423f800b1ca61b7c6548d2f06ba1c0400184ef000a0d0c510831f0b1238bc2d685dd008a36d422b87e70eea295c6c68b1f04ee362c0218d7712523264702858700aa0bac0df803b1d9200243498f17004a002c7298ca90e0234bc1ae877514ae000c27780050686288418f85891c5e16b42ee80451b6a363458f82771b16010c6bb89291932015417581bf00762ca44c78e8d0081009628d8bf307721434666807113123a345fb8ea9176a0092022c0a3032e19740284041936a267a01dc0a305d62dcc0b58414805b00140058589068638bc0048b290c6e30242d688f28007172401d800300ea00ea001c00b008200140038e531d1a32a43808cbf165228ac0168775000635dc4a28db51b1a00242a2898f0a361b7c0ba87e71c0a0444421859b041235040c487bf13122fdc12a83b91d423aa423f8f07008a002c0208005000e002459488430b363a8474686df1ca6) (ReplayFast.packedGroup 6 0x2b1c0518bed1e0e26744ed808d169a32ac0278e5300ea38fc3ed899f09a615ec6c586df1aee001c69780511b523a6c016850d1696252c4df821107de172428d8bf30bda3c5c5178a251d32298a016c03d058e063c1a1856d11e900a63218ea11d922acc565805d011a024c0908d8b0af601846a08089058e00f46bb809f1ca620642e4808b00d63a3426880a7187211fc4068f0702b60c3c0148cbf0b4a24a46d4839903a600dc04680890c8620647838ec91d1a11fc750805d01260484030857b1aee362c6a084d1007a2acc04580a700d6203418782c7159630e40ad8029197e16944948da90732027c0e9849107de082472983f90c76121425980531b6a326470280450a362fcc025808d0af635dc6c585a5125232643218ec90cca34bc6e687bf007e00b405c802f06022672025c29d1e2e17d42c48acf037e2d6c1ba801e806f30fc0618c2310e2013402586df1b76263c6528c991c7e36d408b80370965012e0208f170b1e276402540898c86000a00fc05906862bec00f88ab0b31007e13482c70112007c00c899d0f162394278842b083a17f44ed83a0816701642b684d1007a009c2fd409f8166000c2688a93058e027c00589c6813f0a240238c791c9e06440ae8f0f1a0a027c31f89c680ab01544e340b3860a002c15740af807a278c46c8b71019612bc07140ab858e08146c840a78116031a011c02303c5005e2b582308023004400b80b4806f00dc594409b9376267a00ac0151655025e57688f28037006c5954095811602ca043c0cd16b902160558b2a80ff056428d407b80022f6203bc0010c0d01ce0008d5280d30004670406782ea074a030cd41011a1e0202ecd41011a35dc19740018002002202cc0010011015602a876e809f1c04090829b011a35da003c00719cd012e2ea829d03220b8c3244047800a29a45318191161500e630882cc806f0adc03f80c501fd006e16e85b6802b00140c580aa801f29dc4a8899e801b0344006800f158e001456a815f1be6134416385db00e600540458b010036021401b8313083e10bc60e807b090a0d0460980a10be62c9201bc00509a229240ff834112a2267a00dc00d000a134416385db002a022c00e8a9c802b034400680050116176c555400f801a001406885db01162c0416383f7001e006c00a84b5007a011c01440278116031a00dc00d09a20012007c00d000a1344068800d000a003c15b808b162e176c1fb8441002a2eac10d8027160200dc25a86050212012c02780d1001a00142ed808b17b2062c00d402781a2003400285db07ee022c00a800f056e2c5c2208bab0436009c01c8109009612d4580804f01421d8a027c48517022d3a007cb2b008e36d40688d77197e1bd414d83f71d1a0034002808b0bb63c1c6738d2f058e2c041278175128a36340078aa70fa626046c5857b00e639b449483e714ea01ec64c8e3f090a12943ef83410ac21bcc7648c13138e146c08884111ca60e045f9832712963c5c5fb8cd5005a14ea007c00f138e2cac006800506b203442ed83f70116003c2688015008e0b1c2208bab043600dc3af83131602155402c88f912021d2c027879904fa1be4065405994c6064404a400f801a03442ed800501160b1c02383f7001e26043af8441002a0c4c5d5886507ba1d2c10d832900b2138c7734059809a2cac673899d00b206443a885750c9e29a2007cdb501a235dc65f86f505362cac0068ce71a5e093c4a28d8d041235046e680a71d1a394c4c78e0502ea1f7c00282c707ee022c2ed8f07009e05443cc80f314ca06ec71f8575007a1efc26880611296003c6d782d10b6a0d042418ec918260e045f98489035201da02cca630b2a0412027c0d10bb600340028c1f02be0fdc045804f087a2602027c005096a013c02685950c9e1754324818d01de088449f404f94d20164531404781a20034002808b07d900a605e8428803700340028b2b056e031464a8711048620ba00ac0af08810036005800d165600a402385890686000c2f9801508f2116c22a844f08fa38ac13380871211005600a8ddf0a32145c2c480290006003413d8083034e04cc029801b00062ca459582d900ba164432c401b8036379402e404796522d32014c34301a2022c2ed82c7159e37a401480470b72170c5968cc51341011e00a8dde8053134416380be801b034c0338047001a00540d182dd009e16246ef81330a3200a432c809b00b9019e00a80d30006011c04b8a17057217cc16e806904c6068c033800d04de013c2c4838304f5011e00a89370be6034c006800313b62ca400a80cf13460fdc5e284d31d22377c2ed82150c06011c08380870b99034e00a80d3056e238a069c02718dd03460008008819f0a3414b801511c5002e02a82a50015031e163815d1c5a22ac61c40bf8b322f8a04ec1090e7203fa02ac3f30016022c26180d300aa177c06e405580160154102801d0032035c0fb80bf01b2036c5de80d080ab035c069805507e60234067800b058e022c0fb84c30c1602c422f8c0f0626037c3ec87db17aa027400584c3011a022c163860b08be303c418815b061e085a04eccc7013a047417e409d817e002c04682c7031e08fc06382651546027206fc0d307e6002c261808d011610f445540dd88f6110206dc205058e159c30088a5189a254a06cc4c309b211dc09f83e90459)) (q (ReplayFast.packedGroup 6 0xadc48b8589142e188430a82dd034600142ab855f1632000418b80ad00ca18140b58d068003000c16e8001056e177404b88e48017000c0058007165600042bd8d77000a362c1618db700ba04846c6839905ba350415b82091e0e00a400a818b0bfa32fc53087570b9a312c2d28ec90026304c3f18e9b169a38fc0088e531d42044465586df12960fbc00c8bf3005e006c66687bf1c3e1a7c070800e8013000c0038b2b019a2672002c007165600140018aed056e000412688e4800b000c0038b2b000a0024066899d05ba260400082b7142e185400680c90c7605ac0d185891c96005c18c846308c234ea00bc05f07b22bb4671824b11c90036011800303460b7415b80010796022c5658095187e008403d847704ca091c5a08c908013000c003800516560adc48b4005803a002a001c0050006002400b8b5c8013000c0048acb005900260018027001216640028acf003e12fc018800d000600145758b2b00562ca40c78d0306360b8c3858b07050d0036001800d00121664012801f097e0014567854d0ada2d446bd8b45061e177410d80350472061c05b80830aae235a018c63f0435007e00f8b2a804b00340048025029618c47754025800600242cc8b29165600140c7856d15d616241e683cf07a20fec32b886504562d0c0c3858d05c60bac4528a4700ae1c2c67a85411132297c51d400d800e001459582dd0049001e0068006805f003405c401f801a007a016c00d17f500ae0068420805300345f64027801a2d62011c00d139500760068930803734d42818ea9008500664df807e8023362c2f4400b8016004453a802c8017006406885db000a0b1c04583ed1852002c00c80d1000a0b1c27a8b2b0036032420984d11ce5006600c800716550066002803d00220064013801d02b6001453a8993004600a40ae8981005e001402489930b2a021c18f8e0b005500be2e786ad0b9e26ec4c985950092110c18f802b8baa3a12014c04919be001410b8221050e12ea011c87f118a28543a0401d8002001460f80111326337c0248069003200140158029003a00bc2fe88ab105208c4011899d010e13c417f402f95962aea015c073000900a6327821a804f00140188011004e012400f8b2b0192014c1a28724804f0d640024019800e006400880230322337a011cd8f165500660138011003223dc72980a9000a3a341048001019a03240608d77197e264c5ae86f51a82017475089d300b611fc31d80671e0e3a244e58abb1b16018c6c4898f00460102013c0071655008e5128f168033001402a8d3316550046008800716560014268803d00523a9c02c801100320b1c0458023061e0e245a88ad1149215cc1fd83cf005e01dc2ee82d511ca17f43254023800a0164011802709a200f40148ea700562caa017c08b15da272c4728acb087500ae25982dd02b605ac65c85aa8053009c011800500b200447838019058e35dc71f80991d1a12141a0867d1d12056c76485e1008e001c2ca8b2b1b6e35040428cbf13962aec02d85a51b161f0c494857b05ba17540b58cb90f6a3264718809716ae07cc6998c130622081c1d480710ffa07c42918f16804f0fe40028011000e2cac06280a1010100660088069000e2caa008c00500b200440ae8ad48023001402c84f50022008c1638019165616f4302848705c601642ed82c7007a022c268801109ea18140848079013a00e41fd84a7006610143b18ae30162029408d81370a961ca402b82d709e215fc22983c08047062c59580070019006600680068017001c268808b0bb6008a003c01f001600a400c8b29003e027c0038cdf13260234045864f0986009c11983f30055001e01b8acb007e131c1a08007058e00f412c80a310ca00bc10d8187011e00ec07a403f87e6016404584c70c7e20c41a084e306b20b1c01e802f0bba035201bc01f00322ca4263809f0682016401e82590b8a00be1e9804d07163b1c26b402980322ca400f8bfb15960b1c5ac808b1d12130c0574019803e00a40688bfb005e034400f8019097e0d04005800501160b1c03e802c805f002c01784c3000900be5658b59001600140458091087a0d641fe402d94ca193c5344029803e027c0058ce70016000c000808b09860fcc27180290322009c1198341106200ac32780ab02b6264c00c806d14923b9c07580fb076900ae22f821b187e028a014c359001600f4532857500520c3c0c24029919a20c410b401f807e3b24014899d09e2023404f82c7007a00b474686311e0e304c23f80371956278c25c801f132a00ac27280a2805702343e9804f0af635dc6c582c311ee36341cc81d31d42394c01585f9064e0f14636834306da121467388cc80573c5c2e48d4100c638140228041068602ec1ef401f811a00a40168f071d923a3404f87d3133a13c4609847f1d4200dc655804f0af635dc6c582c313c623dc6c6839903a60b1c31886df1ca638fc00f802f0bf2163c0b8832705ee105c6a88c6d0056086c1fa833d0a46235a01fcc13000500de016809f1d9200a43e9899d09e2267c2698c1308fe3a840468f07058e18c474686df1ca6026c3778e3f00ea007c01785f90b1e0c9c48a82f7082e04145cf821b00ae0294188872d03fe208c532401f803e02ca017c5c91e2e15ec6c58d7719ce010402e829f1b760484037402d9d92027c01487d313de) (ReplayFast.packedGroup 0 0x6001c0058b2b056e245c0048003000e002c4ef84f11656))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808a40804040000004000840000000000001000a0a00000a4a00000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808a40804040000004000840000000000001000a0a00000a4a00000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808a40804040000004000840000000000001000a0a00000a4a00000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 47, 50, 53, 55, 77, 79, 85, 87, 100, 154, 159, 174, 202, 210, 219, 226, 229, 231, 235, 243, 250] 0x40808a40804040000004000840000000000001000a0a00000a4a00000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j20.mp hpred)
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
    exact (j21.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
    exact (j7.mp hpred)
