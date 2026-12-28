import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4566)) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa1d42a815) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0xea19431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1568fc)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43d875) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x16f6d729e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e478881)) (.fork (leaf 0x15629451883) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1656c3584)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1ae17c2b853) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a6ed2a4)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xf61742d84b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233448851)) (.fork (leaf 0x1021c43786d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x161ebc296)) (leaf 0x17a2b45582d)) (.fork (leaf 0xbe1642b847) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2b3)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6384f)) (.fork (leaf 0xf61ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x151872)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1b21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb594)) (leaf 0x1762d459893)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21dc39857) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a232462889)) (.fork (leaf 0xde1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10e1ed)) (.fork (leaf 0x10d197) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc217c2781f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1816fb2a8)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1151dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346288d)) (.fork (leaf 0xf21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023045e8b9)) (.fork (leaf 0xe619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b635469853)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb656a)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61ec39833) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1b434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a25449815) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1578fe)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43a85d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61bc3584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2844f897) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1508f0)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b21642b855) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1686c929a)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae15c29817) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d432855) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x121892))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f22e45a839)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1101f7)) (.fork (leaf 0x1822844f89d) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17def42a6)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3446684d)) (.fork (leaf 0xd219c32829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe619431823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x11018f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c434851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c868)) (leaf 0x15a2944682d)) (.fork (leaf 0xee1642b817) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e324638c3)) (.fork (leaf 0xea1b432845) (leaf 0x120810))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x10e195) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742a84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d639c728e3)) (.fork (leaf 0x2022043f879) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1b21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a839) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c6584b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x10e18d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 56 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16c6d129c)) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c23827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0x129822))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844e821) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0xe21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1341680d)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5568)) (leaf 0x1d62b45588b)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61ec39863) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xca18c22825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x188f0a2ac)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742d855) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43d85d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43582b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1706d929e)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x123816))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x85)) (.fork (leaf 0x15629c51883) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x165ec4586)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xee15c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x153876)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744d88d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1626bd296)) (leaf 0x1da2c45682d)) (.fork (leaf 0xb215c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x10f1c5)) (.fork (leaf 0xd219422825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2b7)) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3783f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee62a2)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc21642a819) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d636c658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c71867)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x79072)) (.fork (leaf 0x16a29451825) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 56 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e8ec)) (leaf 0x1762d459833)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21dc33857) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b234464889)) (.fork (leaf 0xee1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227448821) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15587a)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf616c2984b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c61cc33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439833) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1616bb296)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x18c7112ae)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf21642b849) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842e821) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744888d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5702e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x168eca592)) (leaf 0x16e2d459833)) (.fork (leaf 0x1ae17c2b847) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x19231c62889)) (.fork (leaf 0xee1bc34867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x154878)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xbe16c2581b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619c31843) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1322240c809)) (.fork (leaf 0x10d1a7) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x164ec2298)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1ae1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2bf)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x20220438861) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x152874)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434839) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xce19431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c234466891)) (.fork (leaf 0x10716f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 57 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14f86e)) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1dc39837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e3346588b)) (.fork (leaf 0xee1bc33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722844c889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da39471865)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10e1a1) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda19431845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61d439833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5294)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d86d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16fed829e)) (leaf 0x1e62dc59893)) (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c668cb)) (.fork (leaf 0xee19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214426811) (leaf 0x5)) (.fork (leaf 0x1c629451883) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x165ec4298)) (leaf 0x1622b454831)) (.fork (leaf 0xae14c23817) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0x128820))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17aeee2a4)) (leaf 0x1722dc53897)) (.fork (leaf 0x1b61742d84b) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc576)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xee17c2c857) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca1d434865) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2744a815) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b5)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ec35863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1518f2)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc21642a849) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021e43b839) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce19c23827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2744680d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e86c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1161ed)) (.fork (leaf 0x110197) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844e891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3346284d)) (.fork (leaf 0xf21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61d439853) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea35462855)) (.fork (leaf 0xe618c29833) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x172ede2a0)) (leaf 0x1722d452895)) (.fork (leaf 0xc21642b849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee19c2b837) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62744d893) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842e851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x168eca29a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe15c23817) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d432855) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e6f52a6)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1161bf)) (.fork (leaf 0xe61ac33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c434831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12222408809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14c8e8)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b432825) (leaf 0x120890))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2bd)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043c871) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1776e75cc)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da374668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xce19431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x10f18d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1a233464851)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 56 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16ced229c)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1dc39857) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1a433827) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722644a889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d2394718c5)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1857032aa)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb6294)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec39853) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca19431825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15787e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021f43d83d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc35863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f897) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x150870)) (leaf 0x1e62ec59893)) (.fork (leaf 0xb215c2a819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc33857) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce19c31847) (leaf 0x123896))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1662ac51883) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14d86a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32855) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e31c61847)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x121812))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d857) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de37c6788f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1538f6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3446688d)) (.fork (leaf 0xd219c32849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe619431843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd578)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1ae1642b847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1151c5)) (.fork (leaf 0x1ca1a432825) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2b9)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x176ee65ca)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21642a849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d636c6588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x124898))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xd619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16bed029c)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc2b837) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x122894))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1da1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e821) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1558fa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a433829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c631461883)) (.fork (leaf 0xe61ac31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb574)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1a432845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18ff1862e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x173ee02a0)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b21642b849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842c851) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1696cb29a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xee15c23817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0xde1a433847) (leaf 0xce595242))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d639c718a3)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f821) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1548f8)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da374668c5)) (.fork (leaf 0xe21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x2023045f8a1)) (.fork (leaf 0xd619c31823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b635469893)) (.fork (leaf 0xee1d439833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea15429815) (leaf 0x15222414809)) (.fork (leaf 0x1101a7) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1656c3298)) (leaf 0x1da2b44682d)) (.fork (leaf 0xbe15c29847) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x63e)) (leaf 0x1822e45a839)) (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1528f4)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b61742d853) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e42c839) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c619c32863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a5) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(finish h)⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f8ee)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea394718c5)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x14e29451883) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10817b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d638c6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xd263a88939148905de0bb9072868f05dc8384345971e2e1c5f04343971e23945de43418ea2291a19fc4091886102a19ecbcd0b9e0a8a19dd0190ad6406a19cd05d0c5a417a0bbd06d02ee41ba193ca5f05fd0c8633d8a5f12720bfa18dcb2112762c32186c95b12ca26ca184c847108a0542183c94314890bde17b8bca860b1d2c3bd430392720baa180c24d057108861108bcc85ff1d1c17eca8314890be64df89c117c10bde3bd8c810ef10bd62928c430a4d0bce0c885c904450bc64d88c9f135d0bbe5e588c905c50bb62ad8c490ab90bae4fc8a7b14950ba6500815085cf24ec58442e582ee1982171cbcb14be1d443bd42e186aa0d3c0a742df8a4214a403f856702a90b765e681910b92074a16dc16b106e1f3c3e442d98322155216bcb7516b90b260bd82b4857705ac3e787ff0f910ade1618c3705790ad6223844302a90a9e2228637086d0a965a182a384362f32150c00916822e3c5de429d96d22e1c5b0429b91360a1a14bc9b3193a26da149cb7516ee1012143c9c3137a055a13cc77f179509ce3c18bca84e305140a3815484df0f941f1814e84db0f541e8814e84d7423c84f41d583aa3b72132c1d51db5098e0ea8ed884bf075476b425b83aa3b520c0c1811be109660c08dee84af06046f64255830237aa123c1811bd1065e0cb8de28487065c6f0423f832e377a11ec1971bb908ee0cb8dda8337066c6e242378336370a119c19b1b8108560cd8dbe8427066c6de420f801636d2106c1b71abd082e0db8d5c841306dc6ad4207836e3562101c11b1a79068e0d18d2c83e7068c69541a5834a347a0e7c1a51a39066668781cf033234020f8c1cf19f907be5e486e483db290c6528a4683d302940f3c4c1026d076e4fc8a7b148107663ae88bc83af0f7c0a741d59da2000476941d3842e2f320d3c137008604f20d0cd351a6e067e3898bce833736e40b58dba832f375c6ec819383262f320cacdc7184237220c1cdf31bea071c5e641819bca05bc6f3411d9b4a368c6bc8c1b1af5046608c8d8e8017002c6cf8d8f0246002c0ce81b71b3e04746a78d5f1ae2002c0db811b1b3e04746d08d871b1235e46bd8d6d1aba074c6a641239ac6305c6b2411d9b1e35146058d468017075408e81b71ac206746a981a71a86068c6998123030606540cb819b0302002c84e909b1985002e0058cd08303060466f419b833e33a20cbc19b19ed06560cb8d068307060c68b41238342349208ec1b7033a046c0d181a51aea35dc6b18d651abe353c6a88d451a7e34b468f81230332065467f8d0119f633bc08e8cec8247343c0918d0883ab06dc0ce811b1b1636346bc8d7b03a235c46af8d5103a734f469a8c051a6d07466bd8d791ac6304c6b241cf839e33ac0b38cec839f065467741b79aaa05b46ab419d8236069c6a0411b836e073c0ce8199032a34446898d0b19fe340467d8cef023633b20e7c1a51a4106de0d18d2e834f069c0d281a11a45069e0d18d30834b34640018d1a8347349c0b48d288343060c0ce8d148307065c0c18d04832f066c0cb8cf48337067c0cd8ce6833f067c0d0909b213233020d0c00b199d067e0c08cdc833b060c0cc8d028307065c0c18cf2832f066c0cb8ce48337066c0ce9099212e32fa0cec00b1999066e0c08cda8333060c0ca8cf08307065c0c18ce2832f065c0cc9097212a32f20ccc00b1995065e0c08cd8832b060c6708195032e424c8488cb8832f002c6634195830233520c1c183032a42548498cba832b002c664418399ae06065e38cd280172f0c6624009801231bc005417f801231b40054177801231ac0054175801231a400541718012317c0054007801230f40054005800a2fc4003416f800a2fbc003416d800a2fb40034003800a2fac003400180022fa4001416b80022f9c001416980022f94001416780022f8c001415797922f145ee4155978e2f0c5ed4151978a2f245ec414f97862f1c5eb41439776002a09fc931000d04d6478800a826723bc00541318fe6001a097c7c5000504b63df800282571cec00341298e72001a093c6ef000d0496376800682431af4001411f8d76000a08ec6b70005046e35a8002822f001c3598004822b001c35880048207001c35680048203001c355800481ff000c354800081fb000c353800081f7000c351800081f3000c350800081e3000c34f800081db002434e800a81d7002434d800a81cf002434c800a81a71a4c00440bb8caa002205cc5e7001102de2688008816b0d2c00240b3868e0012058c33f000902be19e8004815b0cec00240ab86720012054c3090001025e180800081130bfc000408585f20022041c1a5000902060d1800480ff0684002407d833a001203dc199000901e60cb800480ef05ac000407581720012038c0b7000901be05a800480db02cc002406b81620012034c0af0009019e055800480cb02a40024063810a0002030c0710009017e036800480bb01a4002405b80ce0012026c06500090116031800480870184002403b80be0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x40c40ba4489a05e05d2131d02d04c50f86815826284bf3f2c12f42579f92095a1a5cfc706960f847ea434b86963f8a243cf3107cb0f1478e42559dda095211fceeb047d08f6774823c87c73b9410d43c584b60f8c1f28ee3078a3bca1f2c3e51e010f8e1f18f0e83ab3acc0ea42159d620852103ceaf040d0f9e75581f284b7120412d83e71d523ad475c43e787ce3b1a240ce9308f739fc23cce6908eb394c1f4ce4107af38ac123ce170477060c70142139b52073a0c1c3d10306091c11d8dcb1b4e084a0c1c1831bed0f466c8826b9ace35f20d0ccfb0341099667c81a0841b099410683d121090836106908c84cb09ac13283d121050996106908a82eb05d482283d7207505d60ba904e84c7098c82183d72071098e0ba904c84bf097c1f08fd884bf0d2c7f3425784ae0f847eb425786963f9212ac25504ae0f1477d425787ca3c2212ac3e31e2d08fe11f8255078a3be212ac3e51e0d08fe1f18f14847b08f411f83c51ded08fe1f28f04847b0f8c789421b843608f41e28ef4847b0f94781421b87c63c420eac1d504363ad4760421b87ce3b3a10ac265042a3ad475f421587ce3b32103c263040e3ad475e420787ce3b2a0f9c25f03e63ad475d41f387ce3b220f8c1f104ae031c6e7823e83e3060c6fd41cf839e095411e82151b99073e0c18df88343081c10d81a103e6073c0f883e888e701045e5446d8fa620dc1fd417382d607040c5817288d300044a4892511f90ef600083bc88cf05ac26e817902e511960b480bf013e021a1dac167076911860b480a3010d0e1e2b48386868705a404683cd010d0026004834288bf2dcc5ae445b8872312421d4455887a302421b41a994863214525416d82de15a40c3822502f606a205ec16d0179113e42b8bce889b21545e7444b90b62f3a224c00111f905fe0bf868e8217042c5e544318ef62f2a217c779179510ae3be8bca85432a04150430b80020c2a214c16b02e5109e0b884d4869b05a40434105820a2f2a087c10f1795041e0838bca821304245e5410d821a2f2a10ec167005d086610e8bcc800b00141a6407384322f32001c00300e50fee0b587c884f709ec5e8427784ee2f4217dc00705f509f613e8bd0846705fc5da420990a62f3a0d2c1690dfd048e0048696818f08cc0638dad1b4a368c09180c71b5a04746d18da51b5e1eb46c78d931afe06946b180df1ac9048e0a68bca818f0fec1048d8f0246109c1fd80c7034a36046b38207043606840f981cf07d207c467c8bf719f5109e1fd8bcb1af635fc06381a4824735e46bf81230349031e6b180c71ac90dd67c983751f29109652c875103d90d961b2836b029d108e3258191032d108606d80d7029d10765208ca1148d106e5e68185044a088220ac051026d103e1e382b5081d1046272814e88030024338869685e7018402682f287ff2c2c6518b0487d30fa468642098412365a19cc33920c50ff619c906087f708246cc41a1834234e210dc21b1a910fe65e880a504e90ebe7a183af1e890fde0d3815487eb00140aa43f19d1639bc73343ef9e8627147a2439b9796041c6078104843f06442ae420f97a2192c04e82748417087c5e6420396de2da45f041d18c9609d20dbc5cf0362167a0cec7ff100a05420cdc807101205420cbc5d5073506560b386c0830324ec58c8984823727bc4f58150823304ec6048140822711142208bde81cb29146548a40801706541f78181032e068c6ea819b0416080c005811b033a06dc6da8da31b6e358c0e881131aca358c6d28da31a6a34dc07287631795044e69e8d510232358c6d181131a8904666af8d4d1aba35cc6c381191b35080e1018d6d041e04746c1420b841e04741058d871b3a002c6db43ef830637fa0cace111c1e0fbc0ca8e0087df068c6e8824304b208de0c18dfc834708dc1f782091b3a068c1058d8887df36cc1048d971b1e36c46d28c1d1b4508260d18d851b0607440d2c1991ad1068e0cc82031add066610483ef07e2068c0d283e903310fc60d08d3a87df086c6a543e99a12016468543e79d86001c76243e59dfa001477f43e39e16256478643e19f9e13147e643d7a0662c8c81a43d1a0fe05fc840420da10e0024844420b840635cc106821b033a353a101c20b07a2068410143d1843635320d0cd351a6e06840488bca878b3bc419b8eee84eb09d45e843c3979a17241df82b50783061c112821e877f2f34114804b0545086e6a280a71a8d085e6d18da50f6a1ec40ab4079979a085c03c821a877b0cbc1b2830a862b00041ab831506150ee65858ca7160d0ede42c8bce876b1d0c36386c087670ecc44e82f887672284452828687630a241418bde875702740aa43a99cf639f44548bce83af0f6c0eb427f84fe2f421cecb9516b502be21980af08710e6e19a855487271e045e54391929625440a8405980b22f321c7c5a709c614821c6c5670ad205521c5c62709c218721c3c17b05e90e162b4817b0a490ade0d682b687070cb42b383818abe30942ac437f94061d7c520437d8f6e1ee45f042e994060ba21bcc74714990dde3a58a0314850dd65148a2702ad0c6e59e831a86e725044be43719c5a390a1b0ca8314990d2652f834886ab2f341108c25054505d6823817520910bfe52f82fe86a73e4c2248f94869f3d9c7bd434b9fb605c47ee4347a0d20d1a17fc93905fd) (ReplayFast.packedGroup 6 0x93e1278bd08cff051404d813c820f041c03581088cfb0f1c06884b30bf119be052843280fb07dc03e81f88ccf24e4331ca5f148919860a4814b17bd0c4e1e483330625197e05a81548b8b25342e2434381460d0a305d00b09be09940bb9011203e0f841fe83470c1519760dc81f6894b123c2528a4b1271196e2fd82128cb3100c62984048b8b2a0c3ae8a408acb2984262845d149508665e68187044a08622b1ca6514d62f82268c3230b8a11220d1c5631c2a2f3470085bb0346387471844918aca13421a5c56506950f8e2b18490848f15f41f1423d8afa08f20d0c5630342091c74d423f8afa08fa25cc57d097107c62b181f08caf158c0d140c78ac6031a0f9c5630afa06840f9421b8342158c2be821b1ebd03260d08563019112a60d08563048e3a5211dc563034208ea0c1c5630342060a109c5630342084a08ec56303420472244c00b09510996132848882eb09940ba426384ca098a1f0c26507c113567f584d489a73fac26942578aca095a12fc5651f76097a32acfeb1fe5194e7f58ff4846729ac119464f8eae280c5204643829e075c1998432837f06fc0e1814e85830b0460c82c28397072c0e6814e8c7b0fc47278e588c77229c4518156821704345f9810a8c7327cc4fa81508c6717240c681d28c63031409e462f878e0ad419f435786ae0d740a746219b4a1eb46d141cf9ed60d4c0e7461d94f6293230dca55148518665e686178322082a30ac83317a2093c16143af875e3cdc78c8f228c27066c58245c5926e24f40a8456d964215b2250cb191619002e2b184a1001616ec709400b83e2002a2b1cdc702fa3722132c563179906860d085c517961b4c13245659f7e3ef42b2861194da2f2a305d07d041901265e580cd059600cc0834031809200c410e45d78bae172458446098936128c5ef44fb844a13ea303ca61091e06a215bc0c3056d18162df853502a9180e2eb85c916191806196844308a917ee6d2814d1b4517e624784828bef1d5c3ad81508beb014c2f9c0330439067e0cf8711081517be63c842a8bdb17242cf45eb9796234436882f68bd324ac57145e7979a06444db89b900b2175c0e945e5919e235417c455b8ab609a42af413f92fe04fc4be45e3806e08722f0c38d05d9020e2aa855d065a020c0aa45df8c8218722eec09f010d16862d08bde8bb7403480e45d9830e15a417645d18aa218a417245c78c5605fa0e7cf7303333e1c7ce411d833204740e745c584ca01040d045c3835a16e22dfc08f088e0cfa2ddce27045a38a2228cf9308a23e522dcc155093200e40ff45b78ab2311c2ae45b192c626d22d7c0a5026d16b65908b068b570ccc2aa45a98bae2f322cac2490496053a2c9c099017916264d98c9b1369161637089b28b070b2c0d682bc8afb3b7c1918ee08acb3ef42528fbe8aa315942a8457986660e022bbc5d3024515d67c58fa08ae7071415c457180aa140a2b7c28702ae247c4dc456d833a2c1a22cc45902a9158e81e85d7207d15462b18bde856f0b2c15b454f9246241c2244181850e055c48681808a97158c2e0855c8a8b1c0c0d242bf857230ac15f41b78b4e06da2a1c7270349108e5e8864b03220fe21dbc0dd026d04ae104812b076d033e14b84228197032c067814e8a5b230429688bc8a7b18fc3268b5a8a7709342894539966e14de5898b0c8a1b189c28641ff83f2307c0ff4535863a110c20645338d920652298c4b7018a120a296c8010ffa054228dc4dd09b6053a211c1910c96108c4db89b3066e175c2aa4519920e112228bc62d0c4e2d7a289c0d1090108d6322865116b508be1178235056905ce12481728a232dcc5ae450f8bf6143213fc19f179509f65e8827d181a09fa286c62d16b9104627184108a1313d424c808f067d0c4e189830a8a0700cc06781af043913ee0bd81fc89f3094c128814e89ef0c5c18544f5844a08a415a44f3831610a20fac1f5185207da24cc22504520552243c80316420ee2240c2cb035a0b1223dc03d045207ea01ac0350392087223cc36d06de053a087cbcb021e300c0844475811e042a1f4cf6f1f110f9e7a48f5e87cb3c7c79943e387ce0f8a1ebce811d290f4672a8e6a878b3954738423b8476390a19cce051c3d03260648e1884b7381470c421b83e6121c7a541f383e60f9479a41f3867207cc10d825b1dcd0ce61e28f2083e70ce40f984811d590ce6123847b1d2d091e12384791d05091e12384751cd9091e12383e91cad091e11d83d71c8908ee0c182471c5d060e064823b1c35032610981831c0d00be007800d02ce014c170802e810f05a4064808d0496021a135ca910dd506660cc8498839f06646c981cf07a236aa109c199042609ac6ca417582ea0ce2244c489067113ae80b902289bf405481144d59fee4022269cff7200d13467dc825e899f3e447d244cd9f1e3e92265cf671ef9132679f8f54898f3d047aa44bd9e823d5a25cc2551e55075675081d489633a8c0ea44ab9cf23a3a254ce4b1cc1002e0058e3a8943002c71c44999b26084a0ccc499033235aa24ccd671b01083683b820c84b341d41064243a0ee41ea11bd07520f5031e0638e2283e3031c710400b818e002c71241a383e23822063c499046e096412180c70346374a24cc1f11c1912460f88e0a841b41e41064177a0d605da19cd05906710ff682a83fc82eb))) (q (q (ReplayFast.packedGroup 6 0x187c3118bde87e30fc430543e78e460f9a0d0c77d0f360682265c72309950d3e391834e81931df406444a98efa1e6c254423b8efa1e6c11d411d8efa04721b8c79b06e112263cd848880171e6c0058e4b1cc505de1f88176868f0fc41a347c38e463d8a3e0c79b1c910ece3cd8e4685f31c8c7b2429b83362c3a01bc3b305360be2017c037005d10a60bc84288e9300dc3a447bf82fa082210dc751117907ce3cd87230efa07cc1f386e104351ef62ca85128d57192c35547bb8b52172458247b99506253452246358c6a191c38b47b1807e1ec23dbcb23160d1ece5b986fa8f6305e43d7c5b503ed1e9e58c8b0680bf0ccc21b40438086017c1aa47a5897e048a370c6e11e5d0fc6832864d20cd08c673a83f0845f08bc118811284e709e463982728f470a3c5e8479f83662f32279c17909e51e6e71e824f1c7d18f67338e730c791e660ac81388f2f017c0aa47958d5e40423c9c949129e05421ebc3d7048d021e05183cd010d1e463a78a5f128a291221dc43b181a10f23c7ce7b051639f23c3c0d1035a0b2c30a42bf81ba0afa3c1cbcb011e127c085478183760b2c061867705891dfe0bd81fa83071df46c785fb030511260a886c70891196e32283f884271df4109865a8efb358c06f8d648e6f396c73787368ef7029413a46218e123cea109c213023a18846c7430986120ae232ec0330cb91dde5e581470e8119be325866e8d3b1a7415a877702a91de6223809b08b51dde1c680048eeb13144d94773814a10d23b7c2071d0a3a62373c3c9029d020604081548bef17dc3734435886a10ca3b2c3870ed910d6629843486971d945ad41cf839e0d2a3b6c2b50c0210e404d81548ed705ec2b4851e8ed305e42904725880a01bc206418f831e119a103c725040d091e3928246842b1c9410a44b18e4a12c20eac72503a907ce39281f284371c9410d4767896e0f1c052845b034e0ad23b2cc9116c50c660aa82b50632102a3b1c74714be29323acc14f02f21d623adc64b013a10da3acc51b071a0bd23abc3c90eab0c941854753967a2c323a6c439086e131419b89b88e93036c028821c8c4b18940bf4741979600e4087456183221582034c43d00d210ca39fc63f0c9a2d8216bc9ed05ad1cf64fc8b5a8e771d1446188bc8c7718ec5e747399e8627547a247379d0e393c1e8427b94aa24e4525407b84f601ec13a473580fe14a2355c1910d551c762d48b3d0e391cce41b883902a1186e4a1861a8e632c8c4a18b0685d72534175472f8baa1c72396c3cf16b51cae316862716c11ca65e681c505b91c9e05284b708651c9675382d51d49031e0638e151c391c8e7ad83cf1eb11c863a685328e3f2f3c4198b750e2205f446182088be318b42f88b608d37123c34d471d8c820b622fac1bd0be91c6e5e681b103a51c663aa875902a11c5e115822717bd1c565868c8d16091c4e25b81a6832f065c2ea833518c2155a387c0d105960af2329c0010b2a2f421dac3cf098a315c367423981f60ed2118c23104720ad22bec9f914fe29021dac19d076912ae2558e731ccd13561e783c70839134e52a89ed14990fde4ab8b06825310ac094843083af075c25b80af07ed097e12f84d4847b097c2694207840e08f20f8c1f11c69031e0638e3689ab194c26a42558ca6401211fc23f0afa0954796470d847e3ca2384c23f1e4d095e7db82568deb038437a42d5979e235c16a8bca8e0f03fc26845938042164a360c365029e1044360469993da1a62344c8c30d1117d606085f48c670704319454f9282153a29dc6790a751c164198bce806b0d7c01a470189b60ccc27b46eb8c82087a1acc0510dd50c4e1ac84ed0625150e4fd8542877b138c1e4831707790f7e12580e107be118218ac4db07b60ccc18a433987c60ce223ac47517951bfe04c813c8dfb2e545b1413f964204fa277c4ed09de053a37dc83316b91be67da82568387070c37bc05504391bd6071814e8223034408846f38fa60fea2efc24d0bbd1bc602881408ddf03841a646ed81aa03640a744918922134a375c0c1035e17ca32acf9d069719547d8834a8dd32f2c13c8c710725054e6d281531b451b9e4a68a8314811b964a686ce8dc33d0c6288f448dbf25540cd46dd900e2c1236dc93b16462c3236cc14d0f622f2a2dbc569031216da36bc1b50372053a085c10b179505962a8816102ca0e3236ac0b302a9196e5e58d7b0cb50f061e08bcc8d271d4c34946cf9496320c52046cb92aa11222c9c2710b251b1e4fb89fb02a11b0e3ae86c28b43168c2d046c5879619141c546c393f229fc20e46c1865e0f2427b461b93da186a35fc6c703291af62628a83034d1aee5e58a5f0da210aa35cc0d50d651ade73d863b1cf91ad616581f8848b2f2c18b86b1021d0906120824517bd1ace050834c8d6302fc060814e8d5f194c80146ad987e1022355c5c90aa91aa62e4855c8d4f1d843af81508d4b0c7434f46a3826e303c09c46a18872311421b469f881a300c203469d863a055234dca61148509fe05284388123024413f469990662dd45b2468d8d1a2f3234bc92908911a563a8869394be290a348cb21161d1a3e01d81188d1b012c0e942ef97961b44177468b8ea2051c5e546899796231c01c81088d0f05f40fd413b8276019c09b46858ec20ba2341c67f034e02bc0aa46819e9a0fba2a1c7570a85) (ReplayFast.packedGroup 6 0x16b244dcb3d129a1c52137c017002209bc32284329133131425b8a4480f701ec0aa4897866e24ac21b449d893a18ac18f840c912b052c257813c8ffb1ff41fd455f8abe0552449c4c514f610e2448c09104111aa60aa838d0d51223e02d803b0271223653b8be0911727b418e885491131ac40a780510231221e4a18694830f2f3424c8155030e082a140c1910501221624c820a910701644d748818ec21d7c234487f8b8a201c40482e888d30544174846890fb27b4212487b9796089424c827110f3023c0854869836221a20c2c225030a082a43bc5a70ed11486046810a80ff148c2d3852100fe0ad216fc5a705bd01a6112822909320cb403446b38d620d64359814e8b27164c142828d17bd115652f830308a9213e5e681b10b9e213a43acbd1014a217434148499272134a0b0c4a3109104165e5808f09360584082483b80de019421c41bf837e1bda356cbcd035a20ea203c6ad080d20b61f18bcd1c2a387441646639286198a439c01f0032026c15a843890e32f2c3888a5904f121be53d894d125626ba436c3c906661152435c4470136051405e48698b4e13ea21fc64b087d219e5918b2103f901a6034838090cb084c1f18e1d0fc2081a276c33309da1aaa431c3330cdd21863688b2b104118464b5842a8183051406044a99cce12a21eecf1907b9125e24b86108a33249428c485f85d22d7242ecbd1030a0fe242dc64d17a20294057479783fe01f43cb485993f20e72426c93b167a21321bcca5f13f20de242bc71703f51cf65ca873c90ab0f3c221869e90a70ad434f4851887213144d7484f8452013c151477f856a13d43bf484d92562a2c4d7484b8a360e02424c5b30b8d211e1e9872c908724ec59185a70ea521060f68a4b107f2524353455f871a0cac2af474f92721d3a0e8cbd10322074239ac7350a4109d6050827486c70f6c1b143a786560e9c1d2483d830a055241dc717041520e60d88499044520de41982d68f4b19243d24835838a19ec2cf483194fe1d7420e45dba0160cec2ed41c183920702416c5bb0fc120ae02b882a8d53061c354482b89821e6a0e0c1c1029d20a6259848285372c6414d4827828a1bfa408c0c5014a12dc34147098e1220420c1cbcb1af6060a412c01b003200742dc42f99ea20be2411c93b09411f2e4bc8b0c8b0703442c1436386c61f2a1eecf2f07de0f92106c0a108b505de0bb820c8437230c10d43c58eba0f1212cc3dd04b1207e27d85b8903b00cc35a41a19cce068240dc215047d096625b825886c31d741b042579f3a095a40ac0c3102920660dd870e902f1c3479d446584a61192312c2d30c490df66d2837d1b450966322827e846f08dc12c4815859606b41624813823a096a408cf3b101f3d443c047c5813e0d323e0cf8d1f411d0e025838c8a671a9c3a744cb814a04f2210c421082912c649e87430a6508fe258823e83ab075411f44b9896212e2121c1d5097105de0bb8242846f05dc11b42f985f2132a3c0c2f91eed07c60f887c0818f031c3e042159d3e08521d9ce33076507de0fb8bca8613093c184474d8d421d323abcb3d0f89161e06f85868cb7196c5e84707849a1e0211cc0f1047103f607e87068b27007c2c944d181fa03fc26844e989ae06c42d385ec87eb13a41fa44958cca1252139c27317951c0618787568c6718cc5e641b987921c02017c1b9005d091e40782468e9f295430e47498cc218c21aec35d0e9106ae0d781ab029d12a625482468e9306bc3a44737929a2c12103ce670e6d06860d082068e971d2c3a781508dcb04840a843e794f61b921e2ca7f07cd0dc61b883c4901f393c254480d94aa250c5254379928629fc1bc47199276066c38c896b0bad06660cc825690171ddc15a47fb83fa2fcc0fd41a383460eca3fcc27102791fde26c86fa836b0b2c0da87b083e72f3470a85bb03e508ce58e88d504651fd616581ad070616e23f9c14f06ae178a0accda502b2368a311c943094117962538bde8a4714a460f8522805f036401742418482055224ac5b30c461254169817e89e706ac279444f807e16d42498357071100de5e780370bca113a3dfc67916ba2dd2359c08d0d650fd60d587be851f0294351428b9cf639f435b828f05160fd23e3c2270f8d1ce612a901083df01640f7461f9e863d1439c861e8fb70cdc21a47c39c022f3470a85bb0fb51a063e186808fe300cc5e547ef9e6e1f7a3f6c71703fd1fae2d4893b09411fa652a894314851f9e1e3811308b51ebe01f87ae8fc70f1c089843c82c7058c0b246d59d3a0852030c0610da91f8671883b28fbf3d343e147dd8b7209c406047db84b60dc2020c041007e25f23eccf731f0d1f561b88e5a87a30dc41e847d1878e0eae15a843d08720ca41d5465f9d32081a034c43d00d2197a3e6c0a508291f2e197830a8f93035c05081368d9b1b344bf47c785a207e2060c09b027900d602880c100691c6638c81510dc606523e2c8030b151efe12884f28f37029435143e794aa250c52643e587ca0f9a34bc9050d2d1bee5ba86fa8ef7250c58746919cf61e8c73e458f8ef62f422c5c93b0d21149629485250c5a1efa2c3c751060115fe5e6858b0b0e15fc2c6858f0bd91ba625b85ae83ef1ba41c986d303ed1df60be81fc8e4726d463b89b88a671b8c299461f9396055a1fec2c705790d1e1fe83468c17)) (q (ReplayFast.packedGroup 6 0x2cf430943098a92074a180cb950dfa32445ad42d98b5226ba16ac3430d810afe06f88b905850ae626c8280852729043678a4b01be2984119428182aa0e34228400996820022122ca83109108ee2d3838684672f2c138887902a9048e381827280132a3c004410d979a172430b40f3846a0ba2077c4b5024501060208bcf1065010602083cb079e14341e683c91006169c5818bcd0f3e03bc5f980330822053c0c6810d063a03cc3b4410d878e0f3c34a85a7079a0f240a781790ff6104421481f705020abc43d40f38f662f3a077c041078e21fc5e688031606169c3cf81f7046601041e7850d0796135c5e787b301de0f1c0868bcd10062c0c2d3879f03ee08cc02083cf0a1a0f2c26b8bcf0f6603bc1e683c9056a0c7420187690a52053c358857b17a201442f987cd014a05042cc858d098612bc15180f30b8e1c5a086c15504e2023c34a80c3021903be1e683cf07920fac303869b0aca1da406f814f0f9a2f42020c803179a1e7c2d381f704660ad45798b031012201c0208803179a1e7c2d381f704662c0c404880705d20ad428686050d4a181c07785650475010613c86050d4a1a7c530849f0b720c8c4be804103ea05f40bc8bcf04e202dc12287a311861dc422542818c0e1a6c2b280df0fb909e6316862710bd08ee06081548467200c3cf8bcd059620920fbc17b044a1fea0f8c6390df5077600f8019079e0ad435041d7898a0e7c17841c783e2389c06386571c0230c471441bf828a156a0d2c83d1799065611d8864830b00440df416993da21520b3c0f10e4105965ca885a82c321143fe4137830a2f3207cc9e30e9d03b6251862481d7279434b40cf96c232bc5ae40b987b2119205bc08f10d502a61698160814f0da42b8408986d617d2042cb6f046500b60b28f92804f17943f140178c9625645e6836d002e009c23f881908de132c052813700ae11f415f80590f9a11dc0448071005a02140138bcd08fe11bc052813700ae016423b8b3d10de151c219408583220e3428d8169010a16a42ab832d035a061a042cb05161a201c404819b05d222a42d886ca805b206426580a5026e015c2d684f300b21f34038802d167a21bc0eb885c805b021403884f300ae016405288b303220e340aa84990a9615e41c082ed02de0a240bd814f066e16a42e98211069a26d44d78091050e28b451c88930db202dc5ef85b30ff600b2044c0a50501009e00b8bcd08fa11fc044895906da009c00b8bcd08fa2a0c59e8b050dba202417487630a262f2a044c1ad057101de5428b3b001101be59a8536805b09e416a81f6804f2f340d680270052005c23f8959005a0004500818f029e2a0c1a18076805b11fc00b847d057225640168a5513da0d82016c47f179a005c23e82b9004e0164014802d12b211dc231846f061201bc1748a8300ee2f3423e80170a2501de3b18bca80df2f340c888070f76029c105402d8322192c4ac80f901e203ec3908bcb032e063c5418343029e146c04b806f0aa9009e23e801708fe0ae43ae8959005a009c03b8a83000228043b18bcb0686063c0a7407780ee202425886e308e6065203bc47d002e2f3423f82b908ee118c237875d1506212418480a706a901be07880ce805b11fc23b846f08c60d545e684f50c9600b41968499013a10e41bc8bcb0596041a016c0a5087d005e1b68bcd08de118c23e847708fe256400b8167005a009c1b480290f9a01bc1278bcd00ee2cf436e8089066e1c8c174875312ca0d82044cb3d0dba093c541824d10b20ba444d843b0ec61b6c27a86b5179501de15e830110b20ff4166864b03220d542bb81d3045615343f1406f86aa2f343e6806f00ee093c053401786da165404b80a9011211bc231847d08ee11fc4ac80170b2a0db45e6809701520b644ac8b04814f192c114822509ea18bc0538499116614d4196843b13f2143a053c5bf10760de45e54077979a1f343ae8a8309a501be5e681910c960af41aa81d30b52188c05c857703ca0774202853f0a5e0bd200bcbcd05b21e7c36d86230c9606441c280eb0c962f3416c86db002e000400a824f0526201c404819b01221a9c17481a5014e190c21f8543143e01bc40c838d049e1cac423852b0a4601dc0a7830b08f2208a075c2bd0aee0b34299840501d603b42e08bcd038e1c5c10545339032029415a843e880b160c1fe82cd17960de43f142d98b522cf432582d885272f3c5e68001049e029414985fd0e3a09bc2028b0513f2201c299429385262d745b089f90ca21c9a067c6e30e32033a1b7c4990ff50db6456836f06da1652459c64b070522b65e688ad09ca13ca456c479179a22b2458c6490c6e1c5a456c0a303a122ae15a843a91530cdc491866e8ab70e342ad82ed065a06241384819814a1c4a1bac16f06e90206105804501011b9633d8818836f13840db4459882206da097c12f0dc901b6036806504ed114618e8522825325ac1438965025105967ca845108b1058e0b2816302be0e32452c14508e91b36247808d08090606143893b0d9a0602430c19310c208b6116820a8e43251c0cd872091472f340e285cf10790f164f183c4907b0a8c105804f10790116105804503a5198613882890cc103963ae8a8301c9228659e8736913b30a40394725888e102235cc08d0d711036392806108191196046846486570cac39745ad9006) (ReplayFast.packedGroup 6 0x29444b28059068a1d3400381130bca2f32144cb9517a219dc1e5864d0716022459e8b55100e253458787570bc6131425b8a4b12ca26e456e8bcd06b20a222f7c8071141179611582a28bc7169c0528bcd036207dc341427b898a09ea144cbd116aa2d5c2868bcf01720a2204ac08b012a0f5412586ee8bc3297452245b7979a17540c885b700ae22722e3c75d048916f61e588528a432f2c065852084df19dc362405b80b61a3a044c08904dd16de5e680570baa156a198c3310e5d115e56d8adf1371114e22b84530e2d16c601588288b5b06c4011801f003617240c34591831215a42ac418f8b2a063c0a7458f8cf619f21c9c5ef0725161e59a8b13161d161625b813c887b0ad40aa832d0879045e08b863a84ef1bfc04c82768b0716543e24581913a074a2bdc94d0ea506160a7836500660612191c32312f909d632682748aef0f3c221843a8ae318f436a44258cf627b421244e391861fc21b9cb19120e0dca1d1c64d0bfe2d6a078c0fb01e2138a178c05907460bc2263c5670ad209c425b81190cfe1d0a25eca830c9d0dde52f837686eb131454186a284df09bc27c402d86ea00b2085c4c50aca1b3c085432f897a131c3708f3a861f0c3c2aa426f89820294197826e84b7084c12d45158cca19b45ef450b8a1614543fd455b979a06440e9455580460074429446d9c3a1f821fdc0170a610e3e3af8761107e0e3a144c16b08da0fec0a7817d0511020e0228083041515260108023003a189c15c45479b1e0bfc6bd436192720d82084c109020e1e5a2a2c6891122042a09fc6d1027d088e38b82228a873cbc1f787ee895b0efc0c34441895a110421d4541878e22aa1c8c19b072114de3888784861315041844533967a2534586452b96321dea228c8bf08a111a6326864516c10dfe1bf8468884f129c213404f809e08a4111418d979a015c5e6818d0baa074a294c5810f6d138e0cd84e28a2701642d481d289f729146568a4287230e441b544e3967a1cda258c4b30fa109f632685f08103020413e402b8056036406a851a88ff25341b5446f8b6a11ba239c94d10fe0daa237c4fb09ea0ad401e81fe8853012c3cc43c996420f22159c2e90d290abe5e6822903fe00ec1aa402b88de11fc0618bcb08e6037c3318cad079e131406a802b05660abc214814f012e19bc5e8447392861a4a237c2af056606e423786ec885310a40c68bcc88df10a40c68bcc88cf18b431380ce845f08bc0d244659ff21aba1a0c8330cc6297c3c683410e750d8e18b836288c70f1c29a43419012201c174834103521e242a286de85fb24e417e431186221d52228c8dd03b103964a680e48897189c3024449811e1c92219c155093200e435a441b8ef205520c5cbd10316196a202c71b04d20eaa201c213006a35e2200c64b0c8507265e681c900a20b721fbc387037e0084119435f818a037c52041bd837a0d7c2f143ed814607421e4c94307910fae5e6820b17fe08821e4c803160d019e033827780e209da1cdca0114060ba40ce83f6859f27e4180417f859e05fa1c7c151124611221a6cbcb028a1e0a17aca8312721d8a179c48f0c5d0a464f1880c840b18fc1e5860084032dcc06741fd891e08ca049c08b01260d320dfc3870501059626b85c90bb20e0c35482710297012c08c400380062f42096c35b106904ae38b81fc80ff130c200400380fe06ec095824904961d443ae8bcb0006135c2e484ed037e2222095c07f032217240dd875d0ea22f2c0018467070a13b404381451111000e114804b028e00e4179800280ff037c0dd807f0cee2f4412684810b0e2f2a05dc5bd0b9a2f7a03dc64d02ca21cc03d407f979e169c45c87610e7a1d740a587511796205416588af01be22ec0dd88370eee01fc3b088b90ea22f2c3ae88af11762dcc3d98b61146a0ba451d8bd10de61f4c41587e515ba2b64095820480ff02a41008bcb05961ddc1e78a3505d228ec0b5807f02d62f2c16581bb0c9a2d345e880a51056021c44a80bb0fca04b456e8ad90256081205dc3fb05b60fac0be84fb0cba13d43418411029e130c17a831701761c5a03fc72b11162f4404382a5062e138c03f420196b614345e880a5010e092444a82c91112053c0a2814900a21f3401984c5098612941cd80910686202c302815505220fb40be82010a3e15ec38b42918c9a112c148871717be16f415142918af60a441724343844a05ec10042c987920c5c14482c90d3d01fe03f869e854b22240a781af04e10a2618b838e817702ec34f420593720a1a0a5c5a70cf622e43b087510eba0ac43388669053e037c45d81bb05122f3c41b875117961d7406f8205023205140a582a509321c5c27a8343079e18a4352434396ba1ecc3168bd1031a0d0c18e86a50af60f24294814f0b220d62152c75f040a064c3a88bcb0eba0fac34286a717a220ac3cd84c5054a22043c989251082100a144cbcb0ce219a420289ed0eee06ec20d822517a209f410580a505060a242de845088370ad4174816b079e1ae420d888b0d3e09c42194451912a2f7a202c40516b510ce18b888888371cac202c64d0b1d100e4b089b8840b064c3a88bcb01be014410283eb0d4e00045e8818d07fb0d0c0a743eb87f60b6c3be43d9938616120d7cbcd035e014420d438589ae17821b6c64109b216da1b5cb3d16090da607d80f10617)))) (q (q (q (ReplayFast.packedGroup 6 0x4c1a08272804b0ef401581cb004a0d940a78bcd0b9e015437b81cd058901de03b89430b0e067a012c4e509e62f32009cbcf004a075c5e5836701c219ec1e385b1016609bc1de8393037603bc2d388c3059e038c242848d092e2f2c1e384b30026028c1ef809500f60fcc369843b087201f40fc83290c6e0902071c0e304de0d9c25980e100560f1c1c9867b01660b3c012803103762f342e7805510d2101416240e388b22f32012c36701c219ec1e385b1096609bc1c98bcf059e00941ef809507e610ec1948bcd0932228a012c36701c219ec0dd80e3038600940f1833c838700ac0e18bcc81c711645e640e18cf6098407085731799038633d836701c6038422c8bcc84c30924125826101c61b02130c24b049219ec0dd8367057a1b045e685cf00aa1bdc0e6c1e3054503be33d86490b9603ba059cbcf03ae2f2c13783c7077a19ec2598367072623440e684e50dea120c24b848d0da201ec20881cb00620e943a383570d7602443d68bcd0b9e01543d283790166074c03c822f075605546068261017907362d381cd17990e9625980a500a60eda03dc3c70966028c12583df01220bdc21883a5147e01ec1a541cd86ce173c41a4031839a00c21d9c74714be29121d2c4c10dda069a1c9c64b032e2f32137c24d04dd0e2e2d48bcd0322012c1ad414b828e052a059c329074a02cc21d421384260ecc70a825a86b716045e642539c9e094c73383d0845f2f342238443045d0d5e24784970bd5080e101834516c10ce6114822509610cbe1e3860483cf015c0f3431994f627ec520430d8da2297c4bf430b898a12dc20e43078b9220e2178c9ed1019047608e83b31c2a204a15fc48906310a962a28bce853b0a945e6407b972a01ea13dcf530f0109b6386832e842b3a1c10a42539d0e197a063c0c71cb909460638e5e8017031c005421384260ce211fc21307c5047608e8338840f06b42194015802a14820c7c6d7031d06860068582832b06540d041dd8b4e1cc20ebc3670b1d07564fc857681730f1c05c41d1914a2f2a0e3c24f057d07064fc81dc836b16a417841a38b5a2f320b3c393179503ae4a080ea81f703ec0b341178b52075a081c103022d02b633384c50995018649c861c806b0184056803510061b940568035100620143ff81c11d2238540e3838b1af6084c41682511cbe075436a863c806b2f445e68061015a2c844a18b0f006a2cf405284ed0b2a07420cfc75d10660a740cf80771119067e5f080f594a20c1a056c0611c2a071c5e681a304a20fec0568e15038e068c72f825101ea0fec40488070346081c3e1811d0426363c03a8d7a81eb206c31e40ad97a202b440d80f50006047410984031b1e35ec461830b0f42198c249835b0cf609ec3de40f58f86081a056c1a31c2a071c186407585d20bd2030ce15038e01846bd8213105a0944056807510060c3a056c7c304a608fc103821480eb38540e380611af6084c4168e5f04a23a440ea86d50c7901865e68061035a0d5a030c3db015a2f340d683fb17a20b2c01f80c301ea2f341ed835d092600fc16581ad07f6230c5e881b503fe1ebc112817d0e3e09b42ee831f089e103431682090122067c088807500c103d64a1821b0ea2198c24f86950c3613143d083cf03fe209441384cb044a03d21abc0c305961852056cbd107b62f340d983fb100e20241598e15038e068c72f82511c9e18f472c823f042a399c7378e850f1e1a4417482cb0f5e1c7c165835d092600fc0da81ff0b720c7c13685dd089e053c1ab80ad081a143c27b42b392860aca1fdce15038e068c72f82511d22075436a863c87b70c3c40181c1100a1ffc17482f48717250c52f82e9035107067488e15038e363c0e0811d03aa20b436a8e5f0c790dfe25b828e863312ac2b881d4861f2c844a18b06861b397c31e40f581ea0c62185c1ad0596030c30a81d88473254411c4289823a0f8a13dc3db0a61094e72f8e5b046108e63718238832f06440cb42518016397c25541c1801612ac7278e5c83172cf425040ff83ee09c2076c4430d49001e0038bcc8173123c1fd400788462f4405c80ed000e1d7c5e786990c1e17f4306875117961d7406f8b3d129a066c58780ff164602941878b19062e1a7c39a82b504e203f207fc0b9167a1d7c4a68bd101da066c5878b2304a609442fe875117961d7444481c10d160514295875703ee0ae207ec04b028103b612982510c1e17f4306875117961d7407f8001140209ec27c40b997a22f3407683cb0eba1d7c3a8894d06162f2c0008a01124a02e431380fd0846155412882a481db001c34c8bce800f001c3a88bca8113015c0f44007800e03b43ae80df172a19341e588751799001e1e580ed17a2001c0c58bcc800f02e43ae84b716aa001c41f85650d4e00040768bd10c9a037c0a78bcd10ba2224044868b089503b65e8825304a2183c2fe860d01da001c3ae8b550d4e000427c8bcd04f71a9c00080a501be22243e688950d16052425b84c3107e2494044851909a216f434f8735088a1682076c00717a21d745aa80df01da1a9c3b08955000213e45e687cd098a12dc525837f0af625ba076c423179902263e6827a800f037c3268b9516aa1d74403816b17a202942f786770b4e0f2c1c580ed017202244a68b3d161e0a242c6859d08f21d5c2c38b1d0bc613142618a4b061a) (ReplayFast.packedGroup 6 0x8c4727806d179600d46bd85fb1c2a0654136834f099a3cbc40b82611f163e847d486f904be06cc24f85b503ee030c13f8205007509fe5e5814b046501ee4f68bd10fee253403d427b8b2a108a0b9c499044e1c5c2a8860b02e509ae028859480f706b4015864b0322152c45980a5179609ac2c284c700f603fc176816d0b66174c330426b859606b4015861b05e222ec26282690fb902660a588b3014a192c04c837502aa16442ec833705b1086639582cb035a209415c85c30e5a03b210ac1b9029d07be23f80f1100e0ba201dc33b204e41443d9803a836f20cc5b987eb0e7e0f0421e411f9e4a3cdc340403f862a2f2c135801d00960854316803e819706dc065883300ca1cec4618807023e0692084c3c7096e1db2065c0cb11362f2c0f78109091e0f1c06581b70dc62cf436d893b0dba16fc04fc93b013e07dc419827901da081a084c0cb17a207bc5e5893b0a76078a074c50903fd032e0658803164224ec58340cb83de032c4198219179607bc065848f078e016441988070366202449d810901d108660d68bcb0596123c1e385bf104a0e341dc8b2303ee16e430282f3065a09f4046884b070200cc28081f481d309e4074410985962f2a074c8250b7e03b4302849902f6042410c403f979616d40fb831f062a123c1e3865901da1814366803f08f603a40bc87f2848b0cb42b385568213219c30140cb836e1d74122403f862a2f2c249803f0b6a1ec4065810884e720cc22840f594ee03d20f7c2731402280c0cd8bd1032207bc39b42738b8a06da135c35d0b6a1d640fb808d05e5086e032821a836f06dc4a68a011406066c5e8819103de2c12134c1f7164614a42eb85d8836f09a40db84b700b203742d78bd0836f230c4198065023e06da081ce7d020639ea134c269179601641bf8bd0842b12645e580c5092600fc2da868703ee03fc10a4269835a171402c894d04d21eec2ad8bd084d32f2c02c88bb06160a3c5e84261901e0fba120c833040108be133835a8243032c1fe411f8242047c45e42258ebe0c6210ac2a502a907e635380f883df01642d4835a83d3064439487eb03a5053626c814c83c704cc1b481f083b30a1417d41d78f561ea410141b7836e0aca0e6c37104a5072e2628a830b5d01b63ea806c836f20bc403821a832f0d9c33a81b6816b02d42914173851a0b920a6c3d30c4e177a030c75100c1050e2cd82dc80db399c737806d042904ee40b8172824f192c0cb4125896e02941db411b89ce0d8a04fc1b303620daa036ce4f07a101a626284b70d9d01964a1806500d20f2c16b406980ca1d44034879d09a501a6032883700b2230c3a8806514b222640368711024a07bc13588eb024e01a40a1809e80d329643a88899035a29344f1811b005604ec0348b3d0db901a61aa863f09b201a2099cb3d0db9049e093867500ca29643a8889900b21f240d684e10b4e04cc3198478826715fc2cf412780ca1d4452c806d0e2204940f7826b11d622644618059148a050c04f412591861b240a6409f97a223a4147813310e101b60938125013d019603283cf078e250c34a406580ca1d44030406580ca072c246848508ba073403641cb92860194536806d09ea2f443a8864b0395073611282290c6a1db20e5c4fb148a131413f406d80b206b41aa406580b201940e584f5067e18a4315875100b22f443258bd109ea089c115819106b601b42e98499065a01840138454839706b41aa406594be1d444618065039614d424c41cb835a01641aa41c38f8e0b4c0894065888e019420441399126199a032c09100b21124032806b04e61e2c09c8939113106ee4af87ca829b297c3a8805905c61e143c5814d018604620d3c54d0aa60d6a0c4cbcd035a13d41aa41418ad213640c486410ab1026604c8145028103f600e801b04e2031407e41a594be0ba41b0406193f201820cfc79f0b2e2c120c2cb2305cd05ce40783af04f5048e18f838881df169c0fb40e38b920e12070cb3d10dd02fe2628a7b014a02ba059c75d091e29843dc40a39186048a04fc8c30a6d02562d381f7089501f65e586d90e1610ba03dc4b70ff101e623c84e880c3297c0304077879a1b9a039c64900fd01762e4856080af175402b84bb074d014e19a864b09821dca01dc46507e100c602e803b00e5009604f805704e202fc0a040138eba15f2007c0a5034d0036015800d01122f32006c00d0b9e2f32006c00d002600941588c2f0cd219c4015800f0062014c03b84f3179901de16a8bcb12861a52029c6c30822028c1e68705046a08bc3504031879e00c4208805308c100c61e780310d821184029c08b179a12640d2403189e62f32007cbcd0026003c009802b004a19c43348c2f056200345e783290d860a7c1e784410062139420882d5014611845e582a70122230c17782e30da61fb2018c013065200940ea84c500560ac4006894307662f2c16a817902e5003e3ae8a830839003601283bd0062003c006802b030a2f32018cbcb064100960158025049609241c98013179e093c12688370d82014c1b2803105562f342e780550dee01e40e984e310b20ad413482670d420f3c5ae8b6f00f601040ec88dd00ed01ee3ae8bcb06822f2c3698a5f02cd014e02981e8804b00ac012875d01122f32012c02b004a02245e64025804a021c01583cd08c202445e78bcb1186)) (q (ReplayFast.packedGroup 6 0x170c18e8065079e05a431487170d6a00cc0a785990621019618e850d061603b43e680ae80b722cc32581910d52152c04784470b25010e00a8bd1084a19a4158867b001e021c052802b112a20cc0e2805b00860f3c032816b0f9e05840c983f90c6e09f444580f1028a052405d808080b700545e888c305620a7c33d800f106600ac0e280ef0b4e13cc44383cf015a016c07f87010d65010e0f68a5e801f2f2c5e88015001e00345e5400f89da17242ec85a700561d9c00784c50691003e32587cd001e1d941e6818e801b00545e8805d0322192c41980a5001a00ac2d383870ece253459e8887079e280c500819b0436010c22382b500960c1a032ca030f26019202dc95909e6029452f866711321af43e682b50876025c0a781a10126024402d831d01621492032c7511066280c50082e90a5a019440086be814f030405381d081eb02840f340f38b4a04b2078c889062e1a7c20984190279016e0aa849900b503960528165112a132c223808f083e0cfc251859281b70f1c00b85f881af0cb40ea406780ce11d202ec4d70c960cb42b3805c819720cc4a1819b01ea161c10140c594c2123c17e40b79e323cbc1f7870881673c8c2a140af879e01dc28684e510ed02663b780c902b2026414540a794c22262051c50509fa0dba04fc021003e00645e580c503f9016e02d81fe813336943da8da281131b6c0fb407d814a12dc210407b80a2069a026c04b06a900ee797881704c100d6053811b07ea13e4090401597a2192c01a803b08e600540d68bd1067206441f5403b802a2f440158088806b00540938bd0802b005444d81ad129a00ec01a88c3002a2cf406588330ea61b74026807b00121d1429c8b1d03ae028c1c88925136a2594308407b97a220cc00a8b3d0dba0da40658035118600ec3a980a5056612dc1e3807b01e600e443980af12ca25ac0aa816f02520a1c06f807d027901ee4218229111e1c4c21481fb01be035c06d81790146053c0008390809b00541b5804d10fe2f44036c679029901365e88035002a19141b48b3d0dba1d4c01d88c30196029401c80a5000e0acc4b2896b025212dc12c842b02de10a415a403b929a00543a98b2306d22cf436e803517a2032c41981f7009a00ec24783c70b7e01b43168463040d01b641983c7164607dc23481a5102101365e88035002a078c29d887c8087225c42840359276005441980cb17a22cf45e5803500760f1c1b486dd091e16fc421809e80772cf423f894d01e207bc299880701e6029401c896312ca22045214039852e26d426287da806b2f2c01a893b002a2f4429d81e2806b005441b89ed000e1fa200ac487127600d400a832717a2192c01c8019003e042201ccbd1035a192c0c8803b0b520ffc01a8015019603ec40381a4802b00d45e5807b078e123c00a85c70b7d005649d8bcb002a0b2c5e88039035a01b201cc64b032209142d483fe802b2f2c03d83c717a2032c40388090366005404e84470eb6116c19b84b5094e045c04784470042007c00c848f078e192c0c888330b7e18e40f8850d0fee1254375840f0a9605cc285401597a2064432581b300f624ec065803b0b521b6c0c8864b007617042e985a9179607dc00a801d065a02cc34e4015979607dc247849902aa16e41aa87fb0072010c02382d305a2070c0bc8015009a02640a740b38a8227143ba40998a3615e2026c38d02c61544026842680f72f2c49d803517a2039443f85c501660b2c1e785bf00f6192c0c882450f7501ee0d6806d84d216e201fc51b0b5500ee1228884806b121c01a83c717a2029425b845b09ea192c393819100760494025893b0f4e00fc0d6820a807f16a429f81850ec900ee1e380a5096e116c27a864b0e4e06440d983550416012c2e985c10a7e14bc084817b02da0a0c089862b0b66149c3f54035806a2f44052864b035a00ec1e78a01140618040cd8751129a04e422387bb095900ee01a894d0d2900d65e580c3006a2804501819b17a2192c1e786011796032c01d84db09ba021c14e403b929a192c3008bcb0322152c04c810b1796052c05281550d0609fc05b8285051a130c304403597962f44325893b01fa00d41e38811035a09a201ac035127603f43d38ff906a63dfc03d8f6b1e5e363c144800b1c02047412884ab0b76060c3ea82311e3212e41f784c9069e13345e58bd101963ea4248803f1b1e0a2408e82510faa08c4797803b0df23e847c5806d0e1100fe0618bcb014a22cc04c803f021709a410885d881fb2f2c5e880a50c9606cc08583c7096e03f406287271022209c22d83c1036e11142e985c10a7e0e1c2d98748821700d449d83ef1e3201ec79783531efe3dac6c782890016380408e8251095616ec0c187d5046212e4264834f099a2f2c0368621101e3e2c7d08fa90df2097c0d98bd10076030c0528bcb112a192c0c888b30a9600fc0fb83c1021605b201dc4d90075042e2d985d3076100fe5e5827104fe04f4601810a806b00d45e880cb1796030c2da831f129a2f2c24f864b032220cc0a5834d071a00fc26c850f0f661eec3b5824504fd00fe4a68bcb032222cc04c82ed04fe0844134403580f62f2c5e880a50c9620cc0d98035078e02e425b80c5102218c4413845b112a04dc0a4803f088a170428a87b2806b0d4c7bf807b1ed6363c700811d030616ec14482510faa) (ReplayFast.packedGroup 6 0x28745c880850e2200dc2f340139276008c3c3820117a2000c0d6870f0ce619ac009893b0f0e000c0d6870f164202340018bd1035a1c3c59083c7127619cc33587870039004e0098b75019d004e1e38467035a0b2c412801d164607dc0df85b9012e1a940198012803b06b430184670c32007424c40198032007c04782f30c0e06a42df8a5f0091025e04b80ae8093012403b404d84520132006c1ad07820032058c11d0a8e084a054c25b0a8e204a003cf7f06a6001a051c23f0a8e0a2204fd00b1ff20cec078405b9516016a04ac19d0b15024e7ff901f0bb6031413180bb02ed023633d87bf160e20143ff863881070734032407f8ffe0e6a036c4b70181018e196869c809f16a4041404b878e16fa01acb210322008c1a586030c9a01142ae838d0596019a018c9f9069500ae4fc8300800f133400340258a0e13fc0fa402380060ada00dc0c907a1004e22981fe800f12440794003800e0024009800301f1004e0038009078a001c0048a7b002625344f1835f00360302009c007106e00240038013129a04cc07581f88027002400389e30fee2f440c886410026175403f836d0656157c01281ab009d004e004800717a229ec4a689e30fee0d7c009401b800e002453d84b70521004e459814b02aa05042ec8337085a16a4441828e800f006c004803109b2006c00380090026012c3ae80350362250c01881970796008c27d801914c20252011c035000e06c4009802b01de189c1e58023109e055201ac04b001200d400d883113f627dc0cd80a2806b002400d8031002600d45e8404b97a220ac009403190662162011c31d0125004e00d8009129a008c419801310b201b45e84023803600244a68a7b01c2016401589f91066210c1af8859070e152413881188037006c5e88191129a008c018801b129a002453d89f917a206444198007013e012c2d485d30f76180c0cf8807164607dc0aa8063063a27e428780af00a2140c110847d08ee02a400e406383b60bac1c7896e8097006c26c800913f229ec2528bd103220d2c3268c610aae0d6c028851b011a09d40318417067d008e114804b0716067c110401d88a61a9200dc0070056006c01185a7047602e400c801d040d008e004802301620182011c031001200ac4198a7b13f212944a6835f004616a4233802b001227e453d894d06be12941fb86da817300244fc8a7b005602e425288330062169c1fb862d16b902e64a6835e8163051c4fc8a7b129a0d7c165874080630024030402393f229ec4a6809f004627e40d9850d03ba0fda011c38d0062008a04fc01f0042027c14940238502008c0c340318a2e2f44326821e8037001c01585490062006400d80b0806300244fc8a7b129a0d7c0158627094a00c403083f71646180a018c9f914f625341af8549094a17641198060800f00241e489f914f624e45e88031000e19ec05c4031801229ec4fc893906be018425280310032007c01082328063002403083c9127227e453d835f17a217240c88031032217241c240079482001c18040e78196039a07dc5bb08d903ce2ba84df0df2032c3ca80e782ee407c07340f189be1e54065901f046e039e1f080ba81cb095427540db84aa404a005c00b0955032e8288264818b41440ba40bba0a20d1a05ac0e70ba100e62c4803880fb09dc5e84011802201f202bc35100ad02ce09d803a81630b2c2e140af8a36119c1ea86cc806300c40a3868d0532043a056c4d70b9203ca053c15f03b1028e49d8b3d1609025e18e80a2812702d43524081967e158a015c02b0012090429d8bd080ff13c419840738b6a048a032cf190165016e1ec856e80870a5c28989b88083064c116402b801201044a182250086201c404802a8087250c58c8b0680832f440048707048100ae363854f02a100a612484dd09e5005670a81f3048e39ec73e810307ca229c30f4009802a135c004400f80a206f2004c01517a2169c00481c50056003c00a894d17a209bc00487b3167a280c500829a801f13b42f6800f0b2a00a40f4402b802a2f440e282b1001f17240c8805d041e0202006c3bf02110026004800300290026006800f002e002400a85c917a2064432581c50105005e5418849018a13542df40098eae003c00a8bd1001a2a0c42480c509aa16fc1378043129a0024419802b038a03bc2d382070a6a18a42868a031402010424085a700fe071406d8017096a129c1888717103a1652020c5e10081010e02180150b922f440c8864b0cf6003c0068a83038a212420e82fd079e29842df80828087003c00a8677001a002433d8a83127210742f084bd1402010641b804104e6032a007c01517a2003c5e5800d15060d2400b84e8801f2f2c00a8321001b00545e88073014a00ac00788950296010c02d800f008600345e8894d00ca1d5a02dc07f00b501ce2e6807280ff168c31584a302fd019600a826f106620dc0e28087014a00ac44a814b01de169c24082cb01520ad412480a70b86019444583cf0c52024c45882270e2e02ec03f40938d6a00cc0a783250c9610da006cbd1001e010c05c802b0296005443e800d0d5622cc2e4864b03221aa4039854b028a0392021c043001e00545e8802b0296029444a86710cd21d5c02d4043801e00545e8802b014a22543388669008609bc419883705620a7c04381c501de169c2798939014e))) (q (q (ReplayFast.packedGroup 6 0x363c44f8e0100b6012459b80808033409c046893b179e2f2c0428f6b07de3cbc7488f191af208fc03f8e4f0066090c264834f018e2f3470a80fb0c7a1b5405b85bb049e011c4fc8379007a363c700853916b62e445c4837d002a006200dc3d71b1e006a03ac0dd179a06b415e824b049211e45e681ad039204342e484ef03ca20d200cc3e90031017625b83531efe3dac04683ef1e5e3a4478c8d79047e01d4700821304a2002c12184c9069e13341e3807f179a38542dd825b0faa393c11883710daa094c05b80650aea3dcc02e825f010e2f44125808f17a201fc125824900f22f32047d027013e01ee5e6866f00f601ca043cbcd17a2021c03f8bd10496092403c4087979a188c2d4864b001901d65e88bcd01ba12dc052807f049609240478bcb0da2297c590807f179e23441278239009201d43eb87ff010e0aea047c4150801012649d8b2117961b445e7897f13860122046c5b717a102260df838d16460c8c291408782622082041cf7f06a615d200fc33b0df2097c39c801e80ff2f34211407390c6063a038cd79179602640e6406d9ed6203c003d00b0676001a033c3cd041901265e586d111a204fc024406384b6020a026c1ad009901767bf83530331015649d818a809f24ec3a9404b97961c0c182404982ae1c2c17b404786a61f02022c353099d010e3688a5f061e250c1b98377033900fe49d8a5f15061d1c5268036807b250c590830c804302cc0104037964201fc187403581aa03d2019c0c70015009e1d6802680433c8c2ba8f370df21f7c3ec8020804f00f40394021899e19542488fff0041005e7fc8016804b0c540c740239ff20cec049402181b6007e07280e680333fe400c401d93f20f9a00cc353002f133c11e8257013d004e0318154800b280422f40038046000c16581ad05ae030c30a4003802600144a1800317a20b2c0d6801d167a20ac25e801f013a023c223801701be0b0c1248019079e28040e085bf012a192431b825d0936128c38b80bd01ee07fa00fc0c30046004c002894317a20074015882b097a210c59e8003059606b430a82bd0586007c1e78a01012a20940fb85b9056a0ca444581d5004e1a8422086290c5612fc1cf83a104ce088a00fc00317a20b2c0d682c30046185400e802b000a08d4286801f0066015437b8397072a0e641178434803f2f441248013000a250c00e882b097a210c59e82cb035a01dc32980ed012a207a00ec005024e2f42002c2cb035a008c002801d05ad00160618004803b030c30a400580062f4416581ad0586092401282bd0046004c00e802b000a111c00f809d0042021c421894d0c96017c01981ff0456019c07f86f0804f0e8c13e888a804b000c0d682cb057a008c30a801d167a004c44d858b0b321ffc402885f05d209e45b9835900062f4416581ad05860924043814f0ca60b242fb814a800b030c00e8843167a25340018bd1059606b430a82bd004a00cc1a180051136050c02e804702a9001641285b9056a0e3402e832d063a001425089c50432115c02881ca804b000c0d68bd105960af430a801d0c9600a40c8808710862cf44a6814f00ee0ccc0dc85990636128441281f70432055434e8adf017e2714021401d859606b4011801d0186185416b401d803a111c00182cb17a2007c04e80870c9600a40c88013129a06b4027802517a206443258087005225340d68b210c06074c028803e804b017c0668033057a07fc1158067028a1bc200ec3ef0046004c051800317a2021c3258f6b06760644805894d1e5e3ea416581ad0b763a4400e8bd10c9606444a682cb035a008c53d8031004e00d450e8033104a07fc1c684f509320c741968245000a16a401b401d803a2c843018045048a012200ece01104a02c40718251204e007428d8e15006602a401287d51c9e3fe411882bf039a1b54264804a80cf111c16582ff0032041c082810f079e128c038845b016a034c304405f829e01dc02f403f807e053a027c2eb13f20f9c53080c300cd012e01d834f000d01261e08154806f27144dc40358026000c16581ad17a2008c4a681db038e27e406182bd07460f9c0c882eb14c2019c2868201164200d43018c610c32155c24c81eb03c202ac28f40278026000c16581ad17a2008c4a681db038e27e406182bd07460f9c0c882eb14c2019c28682c3049608042ca851b062e148c01a88250719004e0098027091e012a009c0230f0e0b5c009402780461e1c16b40138026210c59e800317a20b2c0d682c10e1e19cc33586e50f0e123c49d87530e2a20940fb820705e60cbc048862d0c52119c3958539163a009c2ca8325006e150428084a7025500de192870108d61502013c2cb035a00cc32e81ff02fa1c5c104844d02e204d41a2401397a2049c009401f844e029a009c01317a2192c0c88003059606b4160824b0e1e19cc33583c7091e007c04e808f088e10dc21c833706661314253846b031e140c01981b502221ab4038815f0169007e00f80230f0e0b5a00fc01317a2000c16581ad0582092c372870f091e0f1c32581910ce619ac16581ad003e123c1e3893b0c9606440d68b210c0618641228508803f007428d803301d207fc19680ed044e08ac3148026803b013c04487f480272f440c880230f0e06b406882cb002601b4545893b0c960f1c24785bf16ea279c5af80671712) (ReplayFast.packedGroup 5 0x24ec1b58b3d12560aa414a82ad109a1c8c02c812f12ca25ac18481a706aa17a415780890ad6148c293831703be165410e877f013a11ac21f400180fe001c5e7824f00022dd406740019d22002c0038bcb011a004433d807f1c9e005c6c783ef1e5e3c646bc823f0066090c2648f6b069e2f3c12782010676402c0638ff9127602148138bcd1c2a03ec31e8e590daa02dc022801500fe2f4400580071796004433d82a916422f3c5e588d10da22f340c8893b00fe297c02586030ada074c000826a802b38042dd825b039a01947b98047047a137c73380cb02ee033c29c803101762da45c883e106fa407c00a80190f29007e3748a11110500661f4835304ad005e1bc8bca8023297c1814007800e01fc1278bcf05ad001e1a98f6b1d2235e411f8e4f018e005c8138bcd1c2a03ec31e8e590daa001c18d80551c023fe42dd825b039a00440058471078e01fc5e88007049601ea008cf7f011a0fbc7978f191af208fc019824309920d3c7d4833b0041001e0468f6b1d2235e411f807f17a2393c0638bcd1c2a03ec31e86d5016e0fbc7978f190066090c264834f0496092400b902700160aa414a8bcb000e2f345e8819100fe092c124801700160aa441185a90c320d6c27a801a800f3fe40038fa9078e0044238803f05ea01cc06b81af0031006e32580a500a2017a00cc2af0835005e005807f17a2092412582a90035002e0058bcf00fe093c16b4011802212dc052840080172f2c00b801d0016023400b8fa91ed63a441f78f2f1e3235e411f8f7f06a6393c0638033048613241a7801f204e226c02a8e011ff2084c5e68e150c7a39642dd825b0daa073400c401f80fe2f445e681c50496092400dc64b014a07241e1805e80330cec010400b9796005c00e8017011a2f2c00c902706a63dfc8058fa91ed63a441f78f2f1e3235e411f8bcd1c2a03ec128800b048613241a784cd1c9e18f472c86d5016e020c37c825f013e010c00f8e010b76018c0e7401980fe2f445e6824904960724276814e802f01fc02e824f10b201fc5e88e4f179a35e411f8e1501f639647338e6f032201345e5808d00ba3dac748807501ba005c0b781030ede01947b9801900fe2f3c1278200803300644e283790c9612dc03e8012802f01fc5e88e4f179a35e411f8e1501f639647338e6f009a2f2c5e7808d00ba3dac74880c70c7a1b5405b8075204e24ec2dd803d1ed602341f78f2f1e3235e411f8e4f0066090c264834f179e01fc1278bcb0202045435b802d042e1dbc0328f73008e080400b83e907ba0de400d403d850e00f45e58b1914be060201ec0191ee601943b7825300e239ec73e83a904b6)) (q (ReplayFast.packedGroup 4 0x3ec1288f7f20162f2c2dd81ad1c9e396431e82bf0daa13240068bcd1796002c0268b21035a24ec30183c1056a00441bb8b2111a21b445e684c500d21e4450082e9033a1f3c16d8041104100460338bd10052006c2ad400d9c02096c1b88253102e0be4266800d1f520bfc16b84911b1e3dac03684df009a00ec81380830b92068c26b86f90f2a008c0e7811f095236946d1815302ba056c16f84ad002618a431583830776191c5ef400d979a00042da81ad078e0c541ae84b7009a1de43ac80a100ce110c2378187059a0b1c2e985c10fcd002e5e68001015a2c8449d8603006e14f400640058a220f3c5b9873f16322f3449d8603179606b40008005179a2dcc39f8b191276180c006400585fe0b5c52f8005077e18040c383c10eda026c2238899095e130c43680df0e9605ac00587d3179a23443ff886105b5002e005808b00d61bc40a7400b893a16d418f8407081618a428e837b10ad001e5e68001179606b40058bcd035a175400083510966122c1e3802700ae001a005c2ff006a063401782e10429001e3bc818680032f2c003800100c1001e0008bcf00122f32000c07f000209345e84001811a2f3c03f824f1796002c1568007002224ec5e8800112560e7459e801f049e19ec1008b9508ce013c591831b073a27fc4fe83cf179a) (ReplayFast.packedGroup 3 0x5e7800100062f32000c005179a0004005800500020c4c0034005979e0014004802b17a209342118bcc80132f440298bd10c962f444a18009000a2f2c042806f00022cf40dd857b12da00340528bcd00720164211824903121d341e383cf076a01dc34987cc801b2f2c52f80050e8e2a0c17a8167052e28043c586e30e660a840eb400980122f32002c005179a00265e8824d084500165e58005003a00045e6835d062a2f4400480248017036400740098b2a0fb2002c005179a00245e74005800a2f3a003c27b17a100165e68005049e108a002c001000a0c7c1a9833b1ff2001c1f78f2f1d2235e411f8bcd1c2a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808040800a0000040400000000000000000a000a000004810200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808040800a0000040400000000000000000a000a000004810200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808040800a0000040400000000000000000a000a000004810200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 59, 62, 85, 87, 101, 103, 174, 182, 205, 207, 219, 226, 235, 243, 250] 0x40808040800a0000040400000000000000000a000a000004810200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 31 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 30) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 30 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j11.mp hpred)
