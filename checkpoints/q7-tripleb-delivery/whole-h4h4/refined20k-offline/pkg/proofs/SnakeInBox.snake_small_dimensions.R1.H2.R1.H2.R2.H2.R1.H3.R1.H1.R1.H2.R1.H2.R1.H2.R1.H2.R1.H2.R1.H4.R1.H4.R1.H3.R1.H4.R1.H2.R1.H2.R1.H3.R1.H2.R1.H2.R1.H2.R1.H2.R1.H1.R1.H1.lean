import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842f851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2744d81b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43a859) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc6d8623e)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xb6565234)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x103163) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1378be))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1be36c678cb)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x108a0f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf616c1d81b)) (.fork (leaf 0x16629c51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x12223c46889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xce595242)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x6a054)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15226444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbf57723a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdc5b1360)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xd619c31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635469853)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xca58d240)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e470881)) (.fork (leaf 0x1be2844f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023846f8d9)) (.fork (leaf 0x14622c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba56d236)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61ec39863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10c145) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d85d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235462895)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd1d9c336)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21b43584d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1962ac45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc357f23c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18e31461883)) (.fork (leaf 0x1021842c851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2ec578ab)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f891) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c841) (leaf 0x13a844))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb8569236)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x124898)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1a433863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1be36c6b8d3)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235469895)) (.fork (leaf 0x1021c437869) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x122894)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623445883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc157b2f4)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x114a27)) (.fork (leaf 0x1422644b889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x10915d) (leaf 0xdd5b3364)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x118629450))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de39c678c7)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e23c4580f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x121812)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b43584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x85)) (.fork (leaf 0x1be2844f81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdb5af24a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13a2544681d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb4561234)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16626c49883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x123896)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19a2444688b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc4d82302)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e634c59873)) (.fork (leaf 0x13e2744d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021842e851) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e42c839) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2ec568ab)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1822844f899) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758730c)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21e434867) (leaf 0x12b826))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043e841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11b806)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61dc39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd65a5348)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10a163) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b2354698c5)) (.fork (leaf 0x10c16f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16224447889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcf597242)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da344668c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e25c4781f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc05792f0)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c678af)) (.fork (leaf 0x115197) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619c31823) (leaf 0x1288a0))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba354668c5)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844e891) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xcb58f240)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x20238460881)) (.fork (leaf 0x14227c4781f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbc5712e0)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0x10d613266))) (.fork (.fork (leaf 0xae12423843) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12581a)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31847) (leaf 0x12a824))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb355f2bc)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd2d9e33a)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc3d802fe)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc33837) (leaf 0x13583a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e2444788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x120890)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1b435863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220430841) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb956b236)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x102145) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd85a9248)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x104a07) (leaf 0x138840))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb155b2b4)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea35469895)) (.fork (leaf 0x1021c437831) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a224446889) (leaf 0x140850))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd159b244)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623c45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e88c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc3585b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ba36c668cb)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0x10416f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcd593242)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x1be27c4d897) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15224444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744681d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb5563234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61d439853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19a2744688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f88e)) (leaf 0x1161b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe0dba372)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021842e859) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434859) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc568ab)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758723e)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043e871) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb6d66234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354648c5)) (.fork (leaf 0x105163) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2744d895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1de3ac678cb)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c69893)) (.fork (leaf 0x10a16f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x1662ac51883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239454869)) (.fork (leaf 0x14224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xced96242)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x79072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbfd782ee)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619c31843) (leaf 0x128820))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xcad8e240)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d63346588b)) (.fork (leaf 0xf61b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023c470881)) (.fork (leaf 0x1be2844f88f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023846c8a1)) (.fork (leaf 0x18622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd9dac248)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd259d338)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f2fc)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1722844c889) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19631461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac578ab)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2444788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x102169) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc70881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c6789f)) (.fork (leaf 0x20220438841) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb8d6a236)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd7da8248)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10317b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c437851) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd0d9a244)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1be27c4781f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19623445883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768b1)) (.fork (leaf 0x1722644b889) (leaf 0x144681286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12681c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c69893)) (.fork (leaf 0x10116f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e821) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x121892)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61bc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2744a81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x139842))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd45a1246)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15a2744688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f80e)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba24c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842e821) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac568ab)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc7d8830e)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb7d68236)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b857)) (.fork (leaf 0xf61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x124818)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca35462845)) (.fork (leaf 0x10c163) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x122814)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ec35863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x110619268))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x10815d) (leaf 0xdd5b324a)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227448821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23a473869)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x18624c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1be35c63857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12589a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744a88d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1d439863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x1131a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x123816)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x18620c21803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc4581300)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe05b924c)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xd619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2444788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc9d8c240)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61bc3686b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4b88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x116a2b)) (.fork (leaf 0x12622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb9d6c236)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0xf61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x109145) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd8daa248)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746a89d)) (.fork (leaf 0x10817b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021c436851) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16228448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15626c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc2d7e23c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1422644a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca31461845)) (.fork (leaf 0x101163) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac668cb)) (leaf 0x17e2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x10716f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16629451883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x5d03a)) (.fork (leaf 0x13e26c4781f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394628a5)) (.fork (leaf 0x19224444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11d88a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b124a)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ba2744681d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043f861) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5d64234)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x19222424809)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2344580d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc658523e)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12781e)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f8413444b58e5e2c0c39844b3842a0b7224fc49f14c112c61a98ac5069d12be17a8506895b0a9413844ab89b6298a254c30105f60b32253c6c50e5d129620684d6892f239424b44a3924a247c537449f853222f424bc8e905b9124e39c8aff0e651236049822488cb2aec3c4445d943a137a22cc8231322259222bc88511120b3a229c4d7088f0e141c182cc8533298445c829911790ff61f983fd0873220c48b443386b20d7c16844279dde3bfa1b1c3631a8d10961b18d4488470d8c6a1441f86c6350220dc3631a7d0c161828c5e88230c1462e440f860a316a204c30518b1101e1828c56862b0c546284405862a313a201c3151899100618a8c4a87ff0c546244321864230ca1fdc32118610fa61908c2e87bf0c8461643d1864230aa1e6c00b18450f261a08bd0878f0d045e743c386822f321e0c34117950efe0b08bae86630cc45cf43bd86622e7219bc33717210d0e19b8b8e86272e041a1831316e50e961a18b6e80a7296c02943959642245a1bcc38105990dde24683758d7e1cda1b9c2e506950dbe344868b14dd0da617485c7111e16ea1b2cd5b05ce35721b1cd3b000234f202ec32700ba0cba19fcba717520c8e2e78a608643309c1758c28862b31143658c46861f30d45548c36861331840be8c62860b314c1778c5482c730546098aa317d503ce0798bfe8017002c6078bff0606002c18d8341181e058c5e08bd117c6002c1a08161181e058c6088bf717f22fac5ef8bcf06c62efa181cbd5153e2f5a0b1cbff176e2a4c5dc400b86ca058c1a08bd306362f1419f8bb506622e941848305061e0c54190830300163bf477d8b348017002c5a1430386062d42190c32116b50c5618a8b68861f0c3c5bc4305860a2e22184c323172d058e1a0831b02c20cc419b8be717d22f5c5e88bc117862ee45d88b9f17220da4189830916e22dcc5b68b6102c62d7a1b4cb810cb62df21b2c341063605845fd8bfd17d60d145f18bd117860d8e5d78ba7151a2ea21a2cbeb17aa2a645eb434386862d741718b5e86870c245b04341978e0bb45e4431b82c20cfc5d9416186820d0c18d831306122e0c5c28b7d16e22dcc5b68b6102c22d7a1a1c33717250d061988ba0867f0cfc19b832317290cfe1988ba2866f2e2c0018b8c86632e641748b9a86470c1418d8b86860b0c3c1828b76861f0c541878b66862b0c8418a8b5886430c841918efb1df22cca191c00b16810c861818b4e86370c141898b74860b0c3c1828b64861f0c541878b56862b0c5418d8ef91dee2cc218dc00b167d0c561818b4c86270c141848b62860b0c3c1828b54861f0c3c1898ef71dea2cba189c00b16790c3e1818b4a86130c145a98309061e3bcc7788b2a861f002c59c430986062d1a182c30506123bd47798b2c8613002c59d430596920c0e52d8b448017295c59b400980122b8400542f780122b7c00542f580122b7400542f380122b6c00542f180122b54005400780122b040054005800a29fc00342ef800a29f400342ed800a29ec0034003800a29e40034001800229dc00142eb800229d400142e9800229cc00142e3800229c400142dd94ba296453542d194b6295c53442cf94b2297453342cd94ae296c53242cb8016295400442c58016294c00442c38016294400442c18016292c00442bf9482002a15eca3f00150aee51d800a856f28e400542b593d6002a159c95300150ac64a8800a855f20fc003429b907a001a14cc83b000d0a3e41c8006851b20dc003426b906a001a127c80d000508b6402800a84471b54003421d8da6001a10dc6cf000d08663668006842f1a7c00142158bea001a108c5f3000d07ee2f8800683e317bc00341ef8bda001a0eec5eb000d06ce2f48006835b179c00341958b66000a0c8c5af000d063e2d58006831316a400341838b4e001a0b9c5a5000d059e2d1800682cb168400341638ad2000a0b0c5670005057e00385650009057600385630009056e003856100090566003855f0009055e003855d00090556003855b0009054e0018559000105460018555000105060018553000104fe0018551000104c6001854f000104be004854d001504b6004854b001504ae0048549001504a600485470015049e00485450015049600485410015048e004853f0015046e29d8008822314e4004410f8a6a0022085c5010011040e256800881ff12ac00440f7894e002207ac409001103b6203800881d3101400440e788060022071c2f500090386179800481b30bc400240d785de0012065c2ed0009031e174800481870b1400040bf8586000205dc2c1000102ae15f800081530ad400440a782ca0012052c1610009028e0af800481430574002409f82b6001204ec1590009026e0978000813304ac000408582520002041c12700010206055800480ff02a4002407d814e0012038c0a5000901be051800480db0284002406b813e0012033c09d0009019604c800480c701c4000406180de000202fc06700090176031800480b70184002405980ba0012016c05b000900ae02c8004805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3a622cbc2f31d5915ee2bd8ea10b023a5a2bdc2f31d55109621285871c7510962768e468847108c2c38e38884713b4722441f883e161c71a441f89da3902207c40f083e0d946b3441f8b1a35d2207c5891b051026204840f06ca3592207c58d1ae510262c48d808807100c20483651ac510262c68d70880716246bf44018802100c1b28d60880716346b744018b1235f21b1c363080216bc69544018b1e34e21efc42507be16bc69443df8b1e34da1e0c423078216bc69343c18b1e34d21dec41f077a16bc69243bd8b1e34ca1d2c3a5081e02dc61e8402874b0c2463443438686102420083df18750d0e1848c66867f0f042bd833f077a0d0c1d285968333389c712892914c1065e0cb8199014e1502229ca6308a518fe53184528b5737f46ff85630b5516ee17485c10b7515de53088ed0aed01ce174807900e5023e17480af011e01ca1bec03d06f913d617584f48c7b0ba404980728a630ba4039452f931a263c298852e8a0f180c28344d185d213421c3ca63070e135a31cc27d04e112962528a628c6f0e9c54883a08c671914576864a834b068c55381a489b7136c53140ad85da02b226fc4df14c514ce26b8a6285ef0bdc29945f785da17da318c8bf14c118be45d8a60858f0004163462d917a2982313c2f112a904ce175813288170bc4205462385de1b5a310c2e900e5179e171802e85f3001417c416985de05a2034c00300d10ae617586a4800f001c15c453d85ee290a26cc00914910fa626c8a6287870ba42dd4337801214f205bc3e9016e3074609868318290c0e5ea861b17ad02de2f383c317fe0c0c1e18bff0bce02dc19b8bf117b20f042bd833f077a0d0c2cb83a516d62a0c5b6430397d62fbc1818336816f2f5405b8bd68c0f0a7c13945fb9a1a0a2468545f9924e182c1ca431186220c5c16645f58f96173432345f399261d1464a45f18e7a0dd22f7c49304321d0416e45ed91de23dc53745eb93b626ec58f45978b2e2dfa1e1c3c3180d15fe2bf8ec28bd315fc76045e78786302219fc33f175515ee2bd8bba8bcb27444dd405f807a017c19445e3812a0aac11245cf891e120c53645bf9d3a277474f45b99b5a0d846d745b799c21e7467145b59bfa23ac6ff45b3864e035c19445b18ea607ac16e800505a116be69082a31a3d16b66768cef19c2338c66a8abd199916ae4788a6e8b53111c1ce45a7865e2a0419545a5819a148413944a38946245a2d1c8e711c629ba2d0c231045516660bd827b04dd0f36245817108dd0f1e13f8268877f09fc134436b8bc219ba1a2c4d714c50d06364872e864305ec134431b827a0a140d043158b3a167c1a8430f8df61bf416743058dee1bbc1674161911e222c16740f39b5a0dac6d7400b861e166418283150662310c19083c7077e002c0b0831b0682308c6098c2517aa0d140798bd7182a18845d440f3975e2f0c0798bd7182a19345dc40f397a22efc5e78be517ee03cc60543bf877e2f7c1e6816317e50f1e1e68163078e2fdc606800b184916661848c6c861f31fc63e8599061e31ba2ccc331187e101420883fb861231aa198c3fb0b320f0c6068331078e2fe22cccc210786301c5ff8c1f182a2a9460943c386622fd45f98345066f0c4c5ed433186260efc5f04313878616642d08331066e165c18945a1867e2eb22ccc57b1779165e5be859f16f5163e69680071a5d16366b480051ad516266bb88628b0f38c41fc8e328b033a4c23f8e948aff3afc2738ebc8afb3b7c17b8ee087933b9c0048ee8878f0efc5f283c90af60c6c5e043bf878e15f419f83be8afb2efc2bdcbb7012e2ee22bccc13182a1a5c34882dc8aef208c46045738d96025c3c982248ae315642fc85fb059d15be25382ce888339cc2208e748adb259c58b89688ad722dc530437b83da29b210cc72f04321cca1b8c37b06e20b4211ec47f00b908ee1158225011a0b4411e823b14d915a629c85678a6e159604682d08a73051c29c45639bfa37fc47c8a6086fb07ac0cf437986fa0de22b0c4dd14c5157e30b87f30cdd157621982d1008a12c2065c39d01960e8a2adc17b08ee068a224c9950891139e2738a628ab319cc0d985578cfa0b722aac47108ea29b22a9c3dd125219222a8c1710a9f04ec0e981a68a9b08cc09d82088a9705341124549817202f416645478832105c166454587f20d522a1ca61117a2c5c45f41b38ce606cc337454188660ca229fc26904e62afc3e1453b9172298229cc233045514de1128229014214d611a82d08a631a4c34a8a6e8a5f264c4c7898d13220b74346868f14dd14ae73989951ce9149e24b839f0a4b23d447d82dc8a3710cc1a9451984062a2c1034513854a14460b682708a1f1c3c0d28ab1033d141e2e286428a0b1b1416745038f421e7c53745018e6e2b9c39a44ff993232b227ecce10472338a27dc8c114c1085e0ca8217059d13e64c18b19130d13de248835089eb1aac352437789160dda279c1ad03e219d2179cea705e63aa2278ce731cea266c4ce82dc896f1f3c25b44ef9ba23792276ce3d05e238fa274cec909d113ae20684d6898b131476944e9898a3b4226ac98f131a29ba269c67515ce19da268c5f90b75133635782dc8997122c1a844c98ebe1a92263c73f0e8629ba262cecd05ea3b3a261c59d097d13063378af30ce112fe3f985fd0cdd12e637389ba896f) (ReplayFast.packedGroup 6 0x20fe739883f1ce9219e194886586b60d7453642db88660b6c1aa485d80f608d4104485b8b7236ea42bc4c50d2213a4429469b87f2251c1a5400b884e1a6c00588111901002e1d2800a884f30d409e8c36867f109c020833e90a73b741e44851866202da426c6110bb60f0a425c0b302f220da424c17b108f121c23748458be631ba421c6bd0e961cda420c179006500c602180310bcd20fe4d189a105b91ede05987b689ef0b9427b483d812e17841d0483b87f2250c1d3428f851e261a41cc2e507de0e9a30ac6110c2a0b3a41bc04b006700cc2f348358cea059c337483395d61912418c67f0d0229ba417c67b0bae19e2413ca61104e20a62e6853a90432bb427d459385ba164c2ac481f8cf6175c33a44d18bb6134240dc2e1058d206649a8a60902f00dc2f340878bc2130203ac08700e90a3e14789808f8337346f18df50f811f461d88a6c86cf0d9c168473f853a1f421a1c73d05b90c4e39f873282c70c4c0b18342902b36dc409cd8d1b41204664981db1929203e6fe83b91bfd087635f8987043a1cda406ce571ccd202e1a086c90fe1202664987531929201e65c8cc0900b37f42928dfe835b07bc0d6862c823b047416841fb89f607ec29d480399261d2c64a47f78d92276c1a087f182e61cda3e0c6dd0d1a1b8c70e86e508461f023f3c2b9059d1f966fa8e0a80eb01d431047e19c1638723eacd490f32352a3e8c18704cd1f3614f82668f8b276c1a047c18dd6393c3dd87bf9cb61ef67358e7c8f771bfc2c384c50d220fec27484108f73277c26c47b784fe144a3daccc119a91ec62e183c28f5b099c558826c8f5719e457886728b0b161433e86488ecb271c3b247a98cf6176433a47a394c2209450d853a8f431204237479f8df20f1a3cec5910e660644339478b8f9e1e2a2e4c67b0b92191a3b2c7390ec91e6e3bb839c8f33209c530478f88ee00fc193478d844e2aac114478b8db61f0a3c4c4e70ac11e0e10a85428f0308cc0a2822a8efb1bc437682ce8ef705dc16647798a5e1ce42c186328eef025c04a866e8eeb0a7413947738546025c337414b8272052c0994771846a1dbe04682268dc30774108867489eb1b8427a468b94c22094345476d8b9619ec32347678c2e249c2e5867b0f9e191a3b2c96b12d220843b1c6b105b91d763e486e70f851ce64c8899305b91c9e2e885ba8e37075c38cc03d03491c5e0a481328e27105420982cc8e23067c55781a08e1f074c0eb82d08e1303341f883d68e0f0a7413f816d04e514c604980790a611c16142813903411c0e30783c28e0324a453046998276069a346ce0d1be237546ee468b94c2248c29d46899caa39a220fce4b1c52107a343ce031c291a166ec8df28ce337646f646679b6637221b2c3651b39198e6c48d9c8b1f36246d145898b1e1622330cce719f5197e6738d008cbb14a4668465b997a3342326ccbd19ad101e2038cac86130c2464545b198e6322a2c0c309190915fe6398c84883710043468e1688030ef43458e04877b0ef43448dee877b0ef43438dda877b0ef43428dca877b0ef43388db4877b0d943338d9e86cb0d941de8401083635421b2c3651b150ef62be83bd0cc6344a2bec57d0cc233f22bec52d0cbe33a2296c5290cba334a294c5290cb632fa294c4070c9a32ba203c3ff080e326a1ffc30907fe321a184c3d1061231d2017c00f001a0b8c02584a9005d13263a581e30b61128637682eb0d8a1ab426440578942015a24ec52d093901562968054889714a4225431386261a621a1c31318060d0c2c08c1a87a30c4c1e8857d18090bce179857e8d1f1a3c2bf469585e61a5237fc68f0d291bf67388e828def39bc74146f59ce23a02375ce6f1d011ba67288e608dcb394472f46e39c42109236ecdfb1c211b666fc8e108daf37ec70746d59bf2383a369cdd11bcd1b466e98de48d9f36a46df46cd9b5636fa35ccdab1b811ade2078d948b1b16346ca46b58b1a365a1b1cd0706c51aa668483628ccb342433246a599be33c2351ccdd19e11a8666f8cf28d3f32d4664469d996e332a005c00b194d1a6e0058ca48d33300c1e843138d320c4c5ee469997b22fc21e4ced70791104676a83c8880b3b5c76d43fb9daa3b6a05bc0b7191d0e9605b8c8c801702dc0058c9086630e9463b40b78d320fec2088405016e0cc46204699874a31ea34bc3a518f10f2676c83c8898b3b2c262457f9d7615fa34aceb90afd17a675b85e88d233ad42f442f39d220bca347ce8f05e5165e74685968b0f3a2c2cb457b9d0e15ea212ce2f0849108e716842289db38ac27685871c6d13b62768e428d1b3804345cdeb0d13375c343cdc70d0b36c4338cd9b0ccf0d946c3440f9aae103a2c6cd59081d10266aa84088807354c20145899a9e10021b2c41b0b1216346a683651abd16362c68d6c8b1316246bd43639a360d8a332cd1d06c50f7e68c83de8b5f345c1ef43c19a2a0f022c7cd110779106e331841b0b1e343c2d78d228b1f163c698466399f21986672865f999e197665d865b9956193664b840799060ffe1848c7087a330641a143098b020c2420383ff1872305c1e84309861231922c0cc010afb2f645f6433f96da0cfa213cb6b067d0f2621383c90afa3b921e4c3c91dd9109e21385810afa3b8a2c0c3c91dd50bce1798ea50b023a6a179c2f31d5d165e2cb8ea30b02))) (q (ReplayFast.packedGroup 6 0x2252211ce1f08451d4606789968e9b298440287510e9a16aa4b3c15712cd24fe00a8998830b17f40c2487987de0fe44dc483786fe24fa3cfc15710f102c60588836888b1bcc3cf414b82d6052a024c049133d11067398e7508821112414c82914c1210605e88408703033c1c0863c8b631a5c2d849b9924e17fc48b49b789aa14bc3eb8646936b218442f82ce936703fc53647798ef215b24d7ce1d084526964ed8218934701342f349a188fa0bda4cdc2cf060a1b0c3ac891c93331c4c40d499781a20b324b3c7390d62259248ec6ad05710a3e14782dc8dc7298c29085608d6b20b43fb82dc8bf70a8c3d645bf84fa081221cc3f307ad0e5649384388497031406482cc80df1b8c372404f8a3e0e5456889551336213c2dc8d851d0a259c35a8683133231bc037813910c6268465c8ca90b7e32cc662891707f2366472984bd154e01c40328dc51c263acc1258011001a2514010801919ee247412e86f3102e14dc02787f30f89092e6ea8943049632e434f86a50bf60d8c35b86cf09de203c1768de9073e0b9c17286d50dc6276c37288971bc2373c6dd8da51b2210242d78d0319da336466d8ccd19821b246588985193a202439c496780de04e422346b58bf6092c6548cb90d3e26642df8cb3198a1a94568868318de01bc09c839512aa266c43189a1102232746588cc119b616b435489171b32394c25e8aa700e201945eb8dc51c263acc4b38beb0d6a2b444aa899b122e0fe425e806f154e0194036813900a2111c06482a502091ad65ff84471baa2674026816f0c9a33ac68285af08121ad42dc88170d9e24742778cff0782100c6c98da510b6373c4cb8e850a3d259e03784bd154e01b4038807b12cd26861988bd7191216c4640816307a22ffc5f584470096267e058816f006516fe63785bf0662328465188111902322244bc52b112d26761ff840709fe2044640499b924e29821cacad112aa0e544938a609333147c4e486df13b626ea4cbcdfd07f2250c6f486d51baa1b8c6f086e50a56225a4bfc927122d01960328067040925f6430885f10d125e67038977912a3864276407d8042006429a80890f1901c60388081040901b6036807d040925ce0108019053e14da4b8c64715c619221a1c741068525be37387cf10d21f0a44bcdfd1d8a37a41cf8df505ca382c731889692db218c432832e92cf008400c8535011a02b2434c76b0ed20b3a37ece531cae39b437e86ff098a214c274869110d2161a4b0ca170a791f863f084228d0f36b45668dae84031a1c20f406f897a2584037820104f52586103827a92ab2244530495390be0c3a4a8c9470cdd253e0d48a85034d226e37789db137518363068bd702c62ffc34180b317d60f422e1c6050b861d6c44d494582ea05e4166493f94c222442fc493981c60b4249bc20100de081a49accd519d5214670e86910846161c3dfc8930f7d1cf67358850876b0ed45304535846614d235ec73d0d7a1cda44dc89b0bbe0f0a497c26f152e099a495c739130d24961a88ac3069d248e16685490bcd11162228a6c923f04e40d54621818a188248eccf704c9246e13f81a283d30edc25741e583ca07a453646218122188248cc3e114d9017e2d9805f05a124564498e5a9227025447f491182ee2312486c09711fd187e2e582dc8c3b187c30e82ce8c6f0b9c31b49058b8a207416748ff87462b0c1d048eb85ce0b94471c98915fe260a46cc4330655235653081ad0b75231623b88b69183245c1ca8544917f259457e896a917b23ec39c88bb800622e61d982d0916f00fc0d0454185fe1502457c0d901c6169a453c22b151e089a189c7eb0625228e26b8a629143324c64a81e303d60b4244fc3f7012a0e722abc67b0aad028e0d080a30345050e3398aef0ced04de09b8143026522763008646913300dc0bc81a0912f387437584230dfe224c2628e5b10a639ac27488519cfa161c348482185de0b723e0ca61104218ba2dfc42710a106662df81991c9236f46e78db70f811eee2df87ba8d1f16fc34746e383321b8a20fce490332107a2bdc5bf0af513b60cc84ec8d2f109c34b45898faa1622201c7d5080510263ea84088d6f1f5435b43a5884e0e92198c42706610c2619f8427061102de21380b686cb0cfc21387d506c91976213833f0cb914b6213833f0a590ef619f87d5084e0ef22c0c33f084e16022bec427067e15f2203c427067e101a1ffc427067e0ffa1e8c427067e0f420b1c427067e058a294c427067e14a466b469f80161a7a34ec00b0d391bfe2df86fe85e716fc17946958b7e1a522cbc5bf0b2d161e2df85868dd3392437446e59c921b92211c199084510960cc8e23084922567248e4c91273924727488d829a04ca443c29f0c7106163e5886e80b7068402d81a6830306040c282cc910b09bc55082709103062c0c682cc90ff13f4676487b93822714537487982b216442ac487384fe05ec0d0486f8fe61bcc3e148298c5e2c543164665875a036416843b5924e20a2125cce10496338a1d6c3ad076a29b22c6c35f00760cb21efc7d5033239242df8ccd09fa196c675865f1a0a0f7c33284090b1a36443678da509de36ec36a8dcf0dc637843728df50dd6382c37f8e1d098a108c4298e4f09d2396c3488e6b1cfa161a26eca6309b91a0e60a8683182521b60c3886b853a09ba434c52b1cf9) (q (ReplayFast.packedGroup 6 0x210c35e81a690332a8440c864695e710cc19a806a8aa701042a94aef84ee0a4413746578916194c2ab865713492bb61d682d095d737f41d78dfe95ab2b541674ae58eb61342571c81d0769285601b85e7067a0caa4d9c0e50f1d267634884e881d30c9c19580e91365224e441894313711b4650a8ec50da1214e7628852860732a4181899c867f28546548303067d103e50a83031952103a1b1ca151d8a0d8a37ecec50df90f7e50a8ec507bd066650a8ec503311eee76287ba8ccf285433346d3942a1b4a277ca1509dd0c26181830886cb0c0c65483648cbb0c0c654865c8a5b0c0c654852c877b2854654830311260ef22c0c3030b0115f61818ca90af9101e1818ca9080d058e181816289ff32a427f452999520c0c294469f99521a7a005cca9001632d466544c59d8a1312274cec509d12b8650a8dcc95bf32a46594add995232c256dca151b9d2b5e3658736926321941ac80a903be159a38ec0410e3a0682140c28103aa069a3d1c9310f452b56363898095a7167c40b4acf8a0a299a4fbc59513ed2b3635f899314cd00be01b802e903320641934ac98c161f0a42bcec50d2a215a561c13b129e029c1034773828e08cc29c8773044d2aee1308265017a2aec5614ac58b221d4c52c4ac388a6053409c813292cb04f44b24ac18ada259423f87990b4d2afe5048352957b11fc0d14abb817a02e43898a62916f11fc4e488b6955b02045564ab98cb62ad632f83c095671b2c3974ab1958e0c92556c3f912860e7a554c2d108660b241964aa5814a08aa3aec7ef0eae1d7219bc3f5066d2a8e3438d988d3b32a4659869c8b5b336c2d64aa18c8e2b943254a9f94c2220c493862c90ff333466c887e953b00f42a04a999216240427d4a97922a39aa54ac6f30bd52a4e4c8896a8ef705fc3bd4a918cc21622547c29f04961eb2546c2cd0a92111c31e4a8b85fe2194536848106a922fe4c888be950f0b7c1a54a83997213f4660893495030a7c06687ac94ff0fdc0288a7d89160bfc1a543ff86062ffc34183fe87a30c0c1e84a7b998633543cb4973812a25ca53cc8951b4929de1668a7581260e72539c75f0ec20b3a121c43304862192538ca610ad62c9431743d18d060f423bac1870ee929ae191862e920b29843e089050a8529a629089d48df71bec15c4a67930a2c6c4c34a65827a258a190c27b06412776324864712e2010414481a087b30f644ee4821876623d44104a0185ca227a1b8cdad06e236ba461c3c119d633fa3eac5210d4916be04d822489db09ec1384137814604dc01b82cc8803249c20044278d92262a200c5cd11850cfe44984ed084e1f5419f84011c350f0644983c0881f224c207436391261a8466d836319da1adc68186cf0b5e13bc44a86d51b4a01bc6dd86eb1b9e28043dd45899126162252fc8930b5d1aa644986a894bb224c1b1436591260d9252dc08d0741208641082d094b31bcc3f9873285ab0b541634a57813e02740d34a5584fa1a9239fc51f0e7d294e22384aa92732244530483b87f220ec035893894a30184031839c80d70e9c035839c8f7f09ec3ba46d19b1a369c42d86b91b9e1b446f086d51bea01bc70586eb135e1efc3dd485b9b4e216a527c03f10e529362fe87cb0f85292e1c2809100e5214e6ee8df70dba01bc37586ff098a214c27486910b0e39f47358915135e382c346886d8b6a37a2403cced0b5a16dc40344678ac2119c255473f90da2a5c39f479789fa33aa17bc4e505ed187e2158e6286cf1fec364879681e736b46d780f306cd035630f8a6080ab015406a4a49853e08a40508224948f1774337461f8c3e127a522c59513a1278653088e513c125ce14f8224811302244b944cb8866132a521c237046229b2520c0170022111a51fc6f904f61a9251ec233028e229a51dc355150e0d4251cc49100a20d2a51bc3e3123128be36182b8945b1b1c15c40dd81be03741964a2b93b611444dd4a29846a01ec2df4a27845608cc2b34a2192962b8c3b64a1f812a0fc41ce48939a1a0a2468540b7912602dc50e8c88816f02dc6504a1d9926325455c8c80942b37146e1889114c12846359882512c5283e4c98a610e72172c24f4a0d84f603340bd860694170b641d380e306a52826016802b0351184e2f0883485af0b5c16340b182fe02c2307c60f0c260b3a503c1d903aa29b2502c5c507850196036807100ca02b2501cc9d0be627fa500cde11cfa37d47358e0b135e24524ffcc6f0b62327464f8811190215fa4feca61125218b24fdca3309b111ce23987a093f304ec0f181a693ef0c1439749f58b3a27424f9c7ef0bfa19d24f8c5fd0f8527be7038e090b6a37a433849ed84fa152413449eb93b612d24f4c207126e029c21949e78d92276c4c049e190461f024eec3db14d9275613e80c104d127463fd83409297172c33d8648810f252c04349cb81321d424dfc73912d5091e670824719c51a961348a9b04dd1a8635286a119c2338c66c8abd199926f628f85470a65267e13e82729333004400b837905be0fbc1ce496d87f20b7c1ce486797fe0c0c0b146e98aaa219a372c84f12d9109621286e88807109437243c18782100a1d2c3a51941224e05b8ca28dd3224c374441f9126397220dc4ed1c06386a207c41f0faa0cfc213841a881310243ea840f1b2d265e2048d92912b10246c844ed89da) (ReplayFast.packedGroup 6 0x2c5c6668a7b1a0a297c44a8da51b762b6c36984fd137611fc185837f1cc637a4742817902ea0e0433d8dd509e237846fa86dd0f12394c3278a731972196c32f83c1102a2b846ee868d1be2100c37589ef08463acc3de49ef98de381c4f7880f1606199c45086630afb15f42c4464f8cf61fcc2ff89270f8618ac14c853b05ba257c35f89a50572193c50289b4962f1be40b681728aa70afc37c83ef13b605b46408173199a33dc5f583d113fe2b743418c6f17fe0c0c53d8cff0782398c7428859109e36646c288150b722b842958b1487030fbc269809713320e74166833507020c8c2a94b159bd231bc19880b715be0f444ff8add198e0c0c66185ad1a06297c53d8cff0782265c6d28dbb15b6378c6fa868d0d3a1a8435484090d721b4c36e84fd1d66394c6ea84031bba1bac6f887bb1cfa39ac48a84231c0e27bc4078b030cce2284331865d152105ce4dd85ff06fe1b244e887fb0e6e05cc15a89070e121fec40f89c50e722c52147c21d051d2c563648987130a2894173839d10621ee604b84d2857f070c37c89db137611fc3dc884f06160dfc1f78b15120e217c430860b0df2249c43487ed08021c2415f837f0d921cdc15a880b15161ce44c282e7143d2c5604a80cb143e0cd4195803d0a6e095a588c6eb0f7b24543de87ba8f73033414f87ac8c6f271431b470994661ee231bc2b50d920fbc17e870915160f6c39c898505ce18dc2b083530216219257fc95909f52bf604a8b20954309ec58c4a8b8b96150c10a85ed045a191a3eac27b0fa9038e16880e3065d280e73989951ce90a0e6ef8df11baa27ba08ec2830345045e003811702391d9650d876493670dfc1ee80c107ad24c614583e305ed211e059827d0c0d0d961b285b90ccd1fd627184de8f9b198c333429b853609ac4c246b5946a1ad44f346578eb21d6c16744d98fea13622f3c59f0bcd17c63b882d08bdf1e042b345838b0619f431944f995fa13e22efc6c3057114fe2f882dd0b2217ba26bc37f09ad09d6149827504dd11ce3b585de88c310cc176873888031fb43e142af819a1f32077c0ef1122116c22f834481fb286c41182af080103be07780fd124e116c228846108c6117c4ed83210c1626c44d48861109e217c1e68869142a09ec3f6880b09be139c549847281df116c22f838701dd0dde3e58a7304f614fa077c46308be116c2308451162e03f45318321109e285424489a91362182c493891709be18fc27384e509c60bac09c8a93136a195c2e289dd050a169c3c780ef06be24c448f40fd81fa224422d845f068903f6230845b08a2117c07e837708c61224345ca6309be138c27284e704f609bc5778213043e2bdc31f802501d2271c41287a30d162994585421b85ba1ce410d856c86ef03f4430885f10d20dda239c45f08b6137c273845108c6276c31f82eb027226d455088d505b903f622d845f01fa22441a240fd908e117c22d846108a20f342398601162e249c4ed86f301fa245a423c46308be11cc13d86a48b27320458a40fd8cda03f407c866b0e5e1b2c112447390ce1a5c05b869d15be118422d845108be2c5c42c83cd190232245018add198e1a8443f86a914c6224c239837719ee340c52f840909be228c6ea846315de211c2958e63091236646f4868317fe33347598e131ca6213c43c8d85136616e444a8beb0d9e36942c084ef1b762bfc56d8a7b1bc233fc6fa83c10dba20540378ae10dd637743468df1135e24547358e7d10ae165c73c8e671cae25dc7038dfd1bfe0e3c1db83af09ca2a2a1bbc46308be116c2308451162e249c30083cd13b621bc37987f31352213c48b82890fa61f3c3e389b31276252426a84df0ada139c09e8a930342069c0208ac512960b743a5837688e7118c22f845b08e62bbc53184df09ce14cc1c1806309ca138c23084510912180458b8927136226a4430884f10be245c54989b301d2195c0128041059a19241758b1088e72c5c4498a6308be116c2998dd509be219c34b80b715be1a746f4868317fe33347598e131ca6114423084630bf23664430884f10be0f342398847091236144d98a731902398c2dc8beb19723224295858109fa13946628a0315fe1a8c66c8add0cb629ec676865f1a0a1aa41e08a5f0d6e265c6c688150d9e216c57084ef15b6378c6ee8df51be21b74346806f135e1bac48a8e6b1cfa215c2cb8e791cce395c4bb8e071bfa37fc1c883af148608a412d44f989f2164a0c4c1890c8d2c860658536963f25643e048159b3236142dc8814963b1bbc361891c9637249c3214b1794c60dfc58b45df8bbe281258cc2a50b490c7e18f81a4962f116c22f8532962b160457f4b13892e172c2a14b11832a0b3a587c29104e51e8e2e687a2961b01bc3754b0b86460822584c7f30b31154e197855306550abe157896a960f167c5054b05901e0b44581cdfd076637fa57fc4ff108a0c0a4a6c94d09b113e60ac815d09f1164e40f8592917737f46ff880f1176201257ec15702b613e2268c5c509a11c9e3938738841b04cc10682069527208c5494afb93c2035257cca4304551d2e3a5875305b92bc62ca82ce95d305740ad85570cf22ba440f482b93c22b3406a86c18aae1e7c2c88af10cf113e639c898909f220ac36082dc95ef04e40994af586fe0d120c8c1670c9205940c7873282cf059c0c887329543)))) (q (q (ReplayFast.packedGroup 6 0xb9c4f387950f222812429c5c506c6150c1dc88b88ffb203c5828433157d16a66f48de30a9d01de13d80771b0a31bc19880b70d3a2b7c5f583d113fe2b7466386a119ee297435b88591b3216e436785a910fe340c52f88951b4a36ec56d86d309fa3334640857f0152384c7318de91d0a14ac3fe801f0046295c12388a112e633fc2d283c10cc220542c48ae10cc6378c3338df505061b743468977135e107c2128e6b0dea39f42c388571d651ff629588630dca384c7318de91d0a2c1436a8dd51bc237d470589af084a1bac2958e631d661bfc2628405079213a434885871cfa39ac72989148f772c146f48dd51bc237d470589af122a39ac73e858710ae3aca3d8ceb30dfe131420283c909d21a442c38e7d1cd6394c48a45a990c621643728d8518de0cc405b869d15be2fac1e889ff15ba331c3508cf714ba1adc6cc85b90d9e217c4308c810afe02a47098e631bd23a142d4813b1ca62c146ea852b09de3acc36a806f0dd61bfc2628405079213a434885871cfa39ac48a89af1c1637d46f08adb1b76369444a8a5f1a0616b466185650f6116a613d8077129e218c42c86e51b0a31bc19880b70d3a2b7c5f583d113fe2b7466386a119ee297435b8d990b721b3c42f8861190215fc0548e130b52394c38445a990b2366442f8cf7160a14ac4308e631bd237542b284ef0b5a1b546818a5f112a36946dd8adb1bc237d470589af084a1bac2d447b1992613fa384cd8518de0cc405b869d15be2fac1e889ff15ba331c3508cf714ba1adc6cc85b90d9e32042bf801f0046228427f8cc30b5a340c52f88951b4a36ec56d86d309fa37546f08beb07a232042bf84ff1d6614ac7318e8510a62b8440a83c119fe33ac3268cb90b9a2b944cd45a98a56398c7428eb30dfe131420283c909d21a442c38e7d1cd6394c48a4565924e33046618cb909fe17344cd8a1b0eb6325430288d505321d2a1b1c3a707460b642b2425f99fe0f02123c01f0046091c4508ceb09fe330c66a40779d6605e45318175088e276c37c89bb10c621643728d8518de0cc405b869d15be2fac1e889ff15ba331c3508cf714ba1adc6cc85b90d9e21e442f8861190215fc0548e13124e3a1427e819b0e121b241b1817902ea111c37c825f00ee1b240bc8175088e09ec11987b104be05e40ba844709ce12ec1638945012618f42d4832305ce14ec4ac89848f63081c4cd82e90c0a1d6c3d88945012e1f5203bc077128a0b7c03582d1160e27421b1c4dd09ce3754729852b138a27041b187fd05a227bc50547099d6616e46cc8cf71b0a398c6f48ccd10fe340c52f88951b4a36ec56d86d30e1233340bc8175088e33dc7318255164202545ff86830b2614ac53d8cff1ca60f0440a8ae11bc6375442947099baa394c6f0852b033237d46d086dd1b1a01bc1e086eb19fe1eec53d8e7d09fe39ac6498c95100624540f1870893df167c4e847fd811a01ac47f82e707722c7c4c2436398de0cc405b8adf198e398c6f4869d1d0a0bbc00f8023114213fc6618363100a1fdc3f487fd0b5501de049863d019601dc16847d585be0e72384c8bb0fc1066e0cd813b15e60caa372c03d06be0caa31bc095149116965f58bff0d0619722a7cdf50dba1a3403789af0dd624547358e7d0b0e215a1bbc2350a6a10cc196c2d906a50c2e23f89ba815302a42908a62815302a453140538b3e014a163c2df058d071618581c50ee20b4442c8a0a8617159c42c8a0a85ef138c2b042bf80d610ca143cb011466154a11ec28705ed05ce1e28326815305cc05482bf109e2164544823d10be218417e885904f62a241bf83ef13b621a426889b5061e28b436389bb12b611fc4c2854f05ce0d4c542423d85fa0dfc1f787bf053a282c1e287810ace00f41af832c82e7276c05486f3109e241c42c830b057e09ec4dd847f02e60ddc13d83c504b608f41978359144e295c2b343778c0e02a437988591b32213c2dc8d8518de0cc405b869d15be2fac1e889ff15ba331c35082bf120e09ec305886110be05cc43f86a90d6e1b3c666868317fe0c0c53d8d0514be22546d28dbb15b61b4c27e852b1902398c6f48e8506ee32e46ea865b1bc2197c6fa83c10dba20545708ddd0d1a37c44f78423084a1bac72989151cd639f43dd8eb2852b0f0440a8ae082e71bcc4ed89bb0c160dfc1f7892702e61b243f687090b4a0a5439b872f101604442cf863681530afc13d888504d20f4c1e280a9036a213c58b40a98dca0afc3ea8bff19ee398c6408b1504f609a41e9888502221f544ed86c90dde0a8c2ff827b06fe0fbc42c8907134e26d43cf881f0bb619bc2cf87390ada261409e82e7129e1b8c1a980a909ca0e0258acccd0a56213c34185b91b0a2fac1e889ff15ba31bc1818a7b19fe0f0474288591b3220545708b148dcb276c4dd82bf15de09ec13483c508fe0bdc442811106fe1b9427184dc962f09ec1bf83ef129e04ec09c875105be1ef4542c43300d51ef61978a850659193e56182d08aa7271443d84d5144a261a1c0c4e310c90afe4ed86f9109e0c2c15f885906fe0fbc4dd847f162e0e0454481c1037a282c3c08771144e10cc01e832a87030afc2a987f30bfe276c37c89070f3e320442c8d9918de0cc405b869d15be2fac1e889ff15ba331c350868317fe0c0c66185ad0d52213c6c286b70b721b3c1f7886110be) (q (ReplayFast.packedGroup 6 0x29ec27f8c9510061c7c3a587210ba2155c33c475b8eb62132443c0b3110d215e1428519158624dc521843307c21ef21b4c75b06d107966fe8dff160a0edc1d781e4812302441ce48538ed61342428c1490bc508160f985608407138c1db8543064617341018aa70409208623f856c8ffb04e40e247bb89fe330a3d9c0ed05a11ec627f865a8e4f37f46ff880f0d2116a67318e530a5616a238eca93043517a62eb8ae88af715ec2f484e88e13363c6d0469191f6208232fc5cb11f6150a2b7c3050add194655982268acb36846f885079b6e2b846ee420f841e0e72196c9990ea10bce1198226839719ec0d6867881f3164439840e790160a3a054c739130901de05480e70bf2249c305891700ee03e20e2c27b02da253a08ac71b046208dc08a81b588fa29b20d7c1b5035d03e643183f9151203b430589db04f605b414e81af129e04f409d82f30ace05b4001871b08fe26ec2b689530f661c9a076c2d906b20d4a073c9270152298c03b827b02da0a74137884f10b2218c1388601122e0fe40d7894f1ca604e46378331016e1a7456f8beb07a227fc56e8cc70d4233dc52e8d850d6e36642dc86cf0a1a20447098e631d0a14ac073852b124e02a4531807704f605b414e884f10b2218c1388601122e0fe40d7894f1ca604e409d813d18de0cc405b869d15be2fac1e889ff15ba331c3508cf714ba361435b8d990b721b3c4088e131cc637a47428eb301da0e0c2238dd5049600dc27783ff034613fc23f8cc30ada16b44c98d031176297c19640ed924e09ec0b6829d109e21641388601122e0fe47298c6f066202dc34e8adf17d60f444ff8add198e1a8467b8a5d1b0a1adc6cc85b90d9e217c43084fd1022384c74280f909fe330c2d68d0314be22546d28dbb15b61b4c2d48ae1102a0f0467f8ceb0c9a32e42e68ae51335039e666887f1a06297c44a8da51b762b6c36980ed0706092c75983ff0b5213fc07340ed82da09ec14e81af129e04ec2428a8904de043c0e2835f007a1ef403481cb01da2be2073cae114f6039a196c6d5112a01bc6d286eb1b761bfc56d84c51bc210146fa83c91c16214427441af9512075c0d781d306ee08bc0468433065a0b42179c86110be21a430587ef129224ec268830f136a26ec3e186c70f8e154a07cc16d04f62fac63783ff0a2606ec07c894f0272218c12582c701760e7214acc93192a2284176874a81cf097c40a4077909e02a453180770bf2218c4ed86f3137611fc372885f124e182c48b88611c26039c37989bb10be218449386c90fda21a4564880b0f8e0a5449d8286852b261c147895912ae07ea073c2f30b7236646c28c6f066202dc34e8adf17d60f444ff8add198e1a8443f86a90d6e1b3c27e8ccd0a560fe46408e631d0a039c5ff86830b2629ec7598d0514be22546d28dbb15b61b4c283801f0046228432e8e530cbe0a52283cde9160a1b546ea8de11bea382c4d784250dd61ec2179c383070a1b944a282f3027604e42238a15006e096c19583590acd0bce1c18385128a09ec44c871d088e0bac16785c50a0e27743d7865114090a5614a85a881cf0a7c57e40779b0a31bc19880b70d3a2b7c5f583d113fe2b7466386a119ee297435b8c810afe02a47098e631d0a21646cc85b90d9e01dc729852b0aca333443f8d0314be22546d28dbb15b61b4c073819d192613fc53d8cff0782205457085a91d65039e6c28c6f066202dc34e8adf17d60f444ff8add198e1a8467b8a5d0d6e21646cc85b90d9e159443f8d0314be22546d28dbb15b61b4c4ed807708fe26ec29586f91ca611ec23e887910c609ec640857f0152384c7318de91d0a039c6668cf71cc63a141238cff0782205457085a91d65039e0738dd51bc237d436e806f05e628241af835307320e3c44b8eb285e714ac73186eb1ca63a145828e0b135e24547358e7d0b0e215c75940e79b0a31bc19880b70d3a2b7c5f583d113fe2b7466386a119ee297435b8d990b721b3c43f8d0314be22546d28dbb15b61b4c64086911b0a31bc19880b70d3a2b7c5f583d113fe2b7466386a119ee297435b8d990b721b3c43f8d0314be22546d28dbb15b61b4c27e8ccd04f615fc6f48019003a0d7c45087bd09fe29ec67f83c1102a2b846f18df50dba1a3403789af0dd624547358e7d0b0e0bcc2628405079213a42f4857b1cf2399c72b89770506199c33185890cc2169414f8913012a1a9411480e7021e290a348cde9160a1b5458687ba8acb217c4ed807708fe26ec18285c50a56394c6c28c6f066202dc34e8adf17d60f444ff8add198e1a8467b8a5d0d6e21646cc85b90d9e32042bf80a91c26398c7428eb30aca067464984ff198616b46818a5f112a36946dd8adb0da616a45708815078233fc27e8ceb0c9a2b9465c456580ee3acc42f89db08fe26ec18285c50a561be4729847b08fa36146378331016e1a7456f8beb07a227fc56e8cc70d4233dc52e86b710b236642dc86cf10f2218c430827b190215fc0548e13124e398c6f48e85129e1c246ea85650a8613bc2d68d0314be22546d28dbb15b637846fa86dd00de1bac37f84c5080a0f2427486910b0e39f47358915135e382c6fe8391071e0edc1d787fd013e077c0538a6d022208ba384c9db00ee11fc4dd86f910be0c143028e5310b2218c43080a91c26249c384887904f6214c504835f06a6) (ReplayFast.packedGroup 6 0x10c413d8af701fa0dfc29082fd1036083a07eceb3124e384c039843b0856124464085b91b0a33dc6378331016e1a7456f8beb07a227fc56e8cc70d42297435b8d990d9e0b946f48e851ca6084c07e807305ca21e421d843115ee218c372827b026e01cc24886c9087610c457b88630dca123c4ed82a30326037412c868a826f09c45288129002200dc013813706560ddc0d784328427333443f89730ee213f46818bff14be1a0c44a85931b4a29ec6dd8cff15b60f04369881515c2378c6fa86dd0d1a01bc4d789150dfa25dc14186670cc61624330865b0b4a32e445085cd06b20be41d98542841f1d44134420b870a29d2101c129002200dc09b88d8835f0234117419b8b8e1d6a0c9c85f10c62184493887905ca09ec223812900d60ba44da856f060a226c2cf8737137217fc4a489c5138203b454582d109921a6207ece531d66249c7098073087610c457b8491190216e46c28cf718de0cc405b869d15be2fac1e889ff15ba331c3508a5d0d6e36643678de913b63a1423f847d1376226c43189b505d2181409480fd0b8a249c21d8879091e0b9413d819304e2009c1a980ed06be14d4572822f011a10cc09d8ac3129e138c0cd40fd999a21fc4b984fd1a062ffc52f8683112a164c6d28a7b1b7633fc56d83c10da620545708de31bea1b74346806f135e245437e89770506199c33185890cc2196c2d28cb9192a202450d80fd0e421c7c0e5821a8337077c432419385ca0a441098221073e150c10183af0b9d04a6223893f059904466db8ae0821f00fc48d407380e6298a081c333064903fe2e985ba81d30dbc39c407380e6213a03bc067010223fa039c86301d21be403b803f00e60a144ed89bb08fe0cac19c80ff155e05ac0b7819f088e066a07fc03f08fe0cac19c828502f2043c01f847f06560ce41ac8335064e1c0437286f913b6064c29a80ff050a1fb436487f710861cdc0f1843305da01ec04682dd0416149c14d810281ff03fc12b410f833e04e4223819a8207139c27d40ff944e027c2b340e980ee01cc43186f3007e0a144ed89bb08fe028c1958433066a03a423f80dd017903a63828339088e01aa06fcde91baa3acc6f086ff1bea13147058405135e0f2448a873d09d103761808a1480e72164427886300e601dc4ed80dd0df226ec23f893102f205d4223816d007e0a14193832b0dca1c0419c833506b20e9c29a806b033610cc0cf81e3013e077c06f8a270546044439b80e90d8a138c1db89b50a32171c2a140df8d921fec39b40dd90c601dc039892f053a01dc03989d5078e186c06f80bd125e044414880ff027a04ec09c89ed088e000416f820f0f120e9c03584330b4e1ef406e8ac108fe11f423d8a2b0e0222f407b83050a86138c2e385be81ff01dc039892f052227540888e1314aa00fc67b8285129e0684081847d01ee138c42b8eb281ef219407b4073909e21644318073151201dc0b6884101fe133c22381390e2d03fe0398a8902da148403b8285053a09c430d80df035e071409d81390a920b7c035851a81bf0fe419c89170e021ef2039c85910c601cc75983850706251425e8077007e1484709850d021e33dc142888710ae04f409d8139088e15244918031142a09c419e847f08f60a443de856d07c226545218a6d095e0ec4576407390c201dc01f850d021e0a144ed80730df209544dd886310be11fc372832706561c041f080ff06720cd41ac83a700d6066c168819f014e027c0ef823b01d2138c1db8519068e150a039c86300ee143408780df058e04a409d81390a9218e41488073008504a66cc85b91b0a33dc6378331016e1a7456f8077110e219c4ff8add198e1a8452e86b70d9e04a406f82c700ee221c27e803f0a1a043c4ed82470272152426d863909c60a44074886508f603da123c7fb1b3216e46c28cf718de0cc405b869d15be219c4ff8add198e1a8452e86b70d9e32042bf85211c260a1474288b7129e26ec44d885f136a185475984db0bb6139c1b48a931baa32e42778cc10b5a340c52f88951b4a36ec56d85a915c220541e08cff19d6193427f8c950e4220bc3a5412990fe340c52f88951b4a36ec56d86d3199a037c640857f0a42384c286810f050a276c74288b7129e040c24c849b089612ac27384e315263acc2d48ae1102a0f0467f824714f6112427f8c95052a079c16c835902520be21a3c5c7133501ce04980728087152401f8923059a0d24021833d068e28541d3806b0f7a11ec16883e10fa104a61d58a6c81ef24643de40df9b3216e46c28cf718de0cc405b869d15be01dc443886713fe2b7466386a114ba1adc3678c810afe1484430803f1c26143408789db1d0a12ec7598857027a04ec09c8dd509de03dc0948001007e107414286110bb60da451484330b4e1ef423d870107c2245c521896d0b7e088406f8270883b0c144cd8a2908660c2c1954129999a21fc6818a5f112a36946dd8adb0b522b8440a83c119fe29ec54184ff1436324c22c819d112d03de4ed841d0a92108431c849d0522126409480f6912f0a541ac832a81ef03dc07448579b3216e46c28c6f066202dc34e8adf10ce27fc56e8cc70d42297435b86cf190215fc03b828513b63a1445b894f1376226c081885f136a215c50d85c7152618543ad8ccd10fe340c52f88951b4a36ec56d86d30b522b8440a83c119fe))) (q (q (ReplayFast.packedGroup 6 0x9ec44243e989ce0fa21fdc3fb082122161258606883b09ec125841c8e93171429d4747959a250c533863d0f521ce2214c7470e9229ba0b3c167085121ae218853290cf09fc0b6841c90af058c2bf48439b761bf241dc38907161d441c8482b86fe14ca216c42d1bb91fc60b6886a8d7713941f189a085070a0c218804285071fc43d182828d4f1da435386bb0df5206e3ab8a4c810f16743fd8086902b05b42e347f582da2a823f8c893001d1e8e22f87a28fa30d643de4113822600f402280688a9f1c642a7429b99723304326829a8f9b37dc70547bf9926079c64a47b3997214b427e8a908487250c30b89168483090c12088648f471e8c290460382b6055406a44738c0611ca3d1c893001d1dce09d81e3129d04de09b8c928ec705d40d7475b928a09c23acce73132a39d2354cc930e9632520c9cddd0325188e358862288131aa4204473d94ba102235bc6a90d6d131652e86b6880b131420243fb898a0fea369cadb0da51c6656d8de28dfb2b6c6f043a5874a2b7a05bc0b715bd1b1e6828a5e8d83327c56e46b5928620ea34ec9bd14c50bde17b8a628d331fd453146938a462832348c15b12cd066e447819a81bb11f406e468b8eb22c72333c7a314c102be0578a4a8b1311fc51544f58ed21b1c27a44e989d2262a017c179005d142e28585888cc325dc3428e068c9f1fb43e245bb8b2219ca047c079011d137651a85ba8087137454a80428c8b24cc4b0464382da1efa0b7c16f02d60b320c9ce0b1be2064a2d1c7d30f8e1352021c5a3007e010c0dd81c309ba1bcc4ed81a508fe26ea2d1c4dd0c16168c321431f844a019c115431d863a0c7a2d1c9db001e2b3402181bb03861374379890110be21844dd890709b627044e281a5008213642d1864e89b328c426c464393b6003c56680430376070c26e86f310be21844dd89270c16136c4e089c5122e25040d280410c9e168e24b85a30f8e1a4c322404389ba182c32184dd0de6136c01f804307ba003c4948943122d190e26e860b0c8519766758ab4878f0f1c53d464f8a8613a42e28ace8c87276c26e86f3124e218432787f30c85193e4ed84dd0de626ec0078acd092e249c2a184e90b8a299c36289b48c87217c0c885c5136a15bc36287f08c7b0564360461f938e20944b1461584f622120b9c3d302e5182641685568ba7181430482ce8b8f09ec13745bb843a1ad22dbc5d90bed16a67318e530a562c422d2c4ff0c99168649485428a370a7c3d6450b8cba13f433044ed8a422a0226ec00f13b6298c27684dd0a422a0226eca630a420dfc26e84e713c22b342ab89270bfe250c269882b11be23741518573130113b6449800e89d3255c57f44db88fe28aa25eca2310f50b1e17d82c6893b23244658980893715cc3974499812e19d2225c2e700d511264ff8adc888336e457043478a420d1a21dc9450c0d10be0bc863e885b363419244018de610021e3c3c719d510ae0858a6c857f0b9415f44298b2219e2048c3f701211086430885f133500be064802e883b0a9413943db83ae01a21e3c5b719990f064e389ba867b0cf42c443af835204f44b14391928a09a21bbcbeb18de2ffc341830286df1d8c2b6411d83aa04721b4c41f1cd50d1e1f782fd136509de13b8272867b1ec433043399b0a36642dc87cc866b155c26941898312190a199c549078d0c966d0811085f30a7c276429b89fa33aa14bcdfd1bfe0ebc1db8a6c8507298c57a400f801e213a12cc2970b4108866818a5e8407079438c8b0482531c4c22940f79ce6265473a400f801e298a039c3b90d21003e0398491001d037628583db0479003e039800f10f20b94431817902ea082c094400f80e603dc007822110c6037442f886110d21fb442c82e510c61bcc4ed827b0c1621e4101825910d2226409e8853145e0b3a12cc44705d6214c4da4203873a01ac04b8a05059e1b0c39787370b3e27e428d40dd835e1b94172827b10f2082c14d820301ba008412d8568844301cc07b800f085e218c110885910c2217c43186f313b61fb443482590d861bec3978737027a167c3728415085a09ec44c89f9088e21e403587b284b3214c4da42218ee2104c20a842d04f621e410582cd006e0cac0518432820728f43b940fd861e26ea07bc47f001e276c37989ba801f21640078a6281bf327456e404382060c9a007c07301fa003c0bc81750426005403c8a8c801f03f403982f91b3216e46c28cf718de0cc405b869d15be03f40398a6904b2221c43389ff15ba331c3508a5d0d6e1b3c729847d08fe384c247848305ca09ec6f489db1d0a00340078011017a0c0401989ed04e200c41a4833d05221ef407b870107c2138c11b84411baa217c277824701be120c24780f70852133c0f480430a86171c56140df81be184411085db073e0da41d683b10c9d037e43f8d0314be22546d28dbb15b637846fa86dd00de12ac14186eb01be37f41db8dfe85f30a6c1c28079017218f214dc713035e084a141c61f087612bc1c8822684b300fc13d8705014609642238213017201d421985a710c5096605e80dc848f0c144dd40fd90b203f2117c37914ed084e254812881230e14048420f81160ee41cf41af827222320c9c9af1c0e24544bb86fc81fb03f453141378992325207ec07310f20b9407e817902ea111c431839d012604a207ec0730876) (ReplayFast.packedGroup 6 0x1fcc4ed86c50e8d06564da85dd032a1ebc531854704a619d425e41958ff21fcc06780d113b62b3437986190f86065453185471376218c23f89c9138a206433f852e8ceb1a0449e8674897b1f1c2d184bc84a720b416e8557119e094a297c6810aae14bc41684bd897a26ea468c7f30c79233e46888cf0ce9206606082610c3209443258819034202ac4e547f994621fe44eb894c9633281c4a74b17853629ec40d8ccc962b276c5664b118b5e1d42586c2fd157d2c1e4cb819893e31b9c4f84aff817e00a41664afd80c20e82552c1451549206632588188e2b010438a81a08b6f19ec47485b695f30b7c2a24af591260932579c761136922762e6889c95db023447f4ae988ee074c0d248f383f613ec47982dc910b147c4424817827a1f9a186c17f061a205a572c5910e82124a203c6df089100d605e8035080d2b862f089430fde185c33a41258a2e0cda091c1250246173c19b4adf82da043a56ec17112d92b6e23b803f0b650b6e16d82d0944f159c52b8a2695a31bcc5454acf8dbe2a2a55bc27b04e5129e2ce89e5094d192e020864a954f249c2e289cc9537008400c856893fb27f43cc832694bf00dc0514a538bfe250c26943a5874a324c05b833118de2adc64a43e594c224a41f240d38c02034a232c75f08c9268e09f8aa6883b05b420e44078022268a1e3c407078d28ae5298a6290772b4441d49b38a4226ca4eec17b153511c617f847092a317f452f46bb93ba298a1e6c2ff07990a2e14586ba91731fe445c482b9056298a48ccad9123122363ab895089b3278c26c481b8fde206a301c15d0c0522263a8889290ef10544464075870a02e403a47df87f221da322c7df0c8902c618b80b088e7222423948df94561122382c01d003222822dec023003e22821eac03f0e090f3e33f88de80b30d5402c834a87871ce416e882d11c5094e2de83c2849b0f541e78532841b0934129820c958f2b1c1e783d506892b2e15f82e506a92b1e53180cf01a227242a389db0dbe26ea50bca13142e29ba561c9db13752b064e48a8a957f10cc544c35315120d524c4c9c909990b5616482d4897b12f44c441698466074c0b44ab98aae0b742ec867683030604138434d892201441a68a3895670b340c0804d03a110160bd8404953b005c0088447073915161fc854515120d4a51dc0df0be6112216bc2c905ad0f1e1e3825e92ef38244bb42d394760d3c022804b05a20b4c16644b3831212ca525c4770032006c54e43118622292a557c0a104512a9e36287e68a330a1429a806502761462550c1bb03720d2a103c1390482081a1a6cac7069902b605689b495371be4545c9db1375144613f8510950b0b3425489a38302268a403ccc110fe336c403475b84fe1d6a540c6cb0d92089253ec5cd124e191a294c3ef05ca01aa1e3c3d10d2e322406f8cc30a520f1c27f4a77812e02542af4975906227ca2eac9751cc50f0e2ea83c28a5b0d34565835289ff0f4434b8c8901be15fc27f829b197214b427e8ab4909311dc42448479102211a53ac77b08ee11ba156c2ff055928563c086af142929a60a7822494bf1fcc3c54a3d886601de04680770451284619c867090ef0b9c43b834a8ebb185c3ae42ad855a298a45fc823117d0d5e0268356939b155c4b842ad8a3e0ab23b3c09312691abe1ac8a108a13272435742ad947a0ab43b389cd0832182c3e78583091621644e48a0b0d5e133416e8789000a111c29a804d0a121e3251ec60b0fde1f3c37387c30ed628f252ec4ef0da92736156860b0f9e160c4e4842b0ece1332322c9cd0c8929562e28970855b147c1e6841708320ab2284c399072e29f2238c47106ba169a23ac50908e92936355896284830d641af8240949702c416646af8d5e264c2b642ad830e152414e899e848b0ab419b4241848a0902508c2d906a90d861b08626939f286c4e744cd8e7225a454984cc939f273c50840658a6a019416849f18f9e27c208fc047069d046608c811f05a1092603b82d0848b092412282d0821b04342054a3d8f9e1b9c5648769136923862f08497105a28d4470406580f601924c7c59f124903a64c6898f01d128be2cf80510cdd24d60a7822481af031c06b85449263330449a825e879b11dc1e6447588ea24c2515c5b10be6037a056c6ab12c501c603b807b020e022c03880ac942b282c2b34a0d9276128a505c04714130d7c4924a058c161f3c3b385830e710f5e1f783d693ff21ac731446594361ab448e85cd0f961b2c232822a93df33ac36341f383e612aa4eec4e309551b464c48b01130906666d286b909de36343688da1101e03cc0cc49d5957236324decdbb0da526860e9894e92db0a144624967818a1eb23f0c8050fc1064e72986fd1bea1b64037819292c300fc0ba8704864b36642dc832492a31fb43798936928309ec352493f8b3a25422b2cd8d0ac9101613d805a879310141e449378f962b2248cc419082e2462499c5db0cdd24663a8832092270b9c46483a68c7b055c31e49019c0e108a433c0b310cd185614e861491bf1f1c32348dd932e369246cce09084523562c88738850703bc14146f18fda1bc42ca83408fcf1df43f348b9929227ea44bc17715ed104627e8ab50cb610441bb4887859e1ab44b1488582f60c8454d85c68857139c26f40f581ea10aa2cdc77d059e166c3f683408823)) (q (ReplayFast.packedGroup 6 0x1e7c379801b05ce098412d82510bd626ec23f854f065a130c2ce80970f3608a41d083bb01020174071432d84a2096c1308265032a006c30c87f30f3e1584273826b0de6276c4dd847f0a9e0b9c19683ef0ab2119c24c436193b62fac1e886970d062ffc1848a3b016e331c43f8ccd00161a843f9879f107e1bcc7428eb31bd2394c709832f084621644278cc10b12366425c8d8519aa16e41bb8dd506c22c0c1ef4411832a2fac1e886970d062ffc1848a3b016e331c43f8ccd00161a8430c87f304d61bcc759801b1bd2394c132826104b609443a88e13109e064c6c286b7065e276c250842309722a0c4ff84110d8e265c00e442390c6064c42c86f313b62b4423f857c865f32e4197893684d7298c00d82e7032a0994130825b0c32094427584170832092c3a887f30f3e1bcc4ed846908aa116c0c9826b05da06cc40f867b062a134c19a8097155e10ca135c5a90e721584530842307ca09ac2b945a990b215f63f9879f05ce156418a89250eee126c24c45738d4e0b722acc56109ce28f42a7c2ef014a0b7445f8a6089e7324c64a874f0eaa29ba275c265127a099430c8a61124e0e1c48b44bf93b6261a24dc1c9044912663f9849b097d119e2cf835288cb0fbc357443587de2c32213ccb909fa15f2211c4e712d626a2202c80f16061c9c387803d129e068c09e882087cf167c43182e507de124443a834a87a725f44f8432f8ebe0f94530429b9d6616e47098e530536375436384ef112a36946dd86fd1bea1b7403785a90fc22982102cccd0821060e0ca825b133102960528a570455006e53189cb04ca096c128801b03060cbc4c883d313b6238c1e5840d082a104c115848d15a212e4166819308fe081444c43e5924e21840b0891687a71b2c21b89828797276c213432f865e0f2a19ac22512e61262197c32f0036096c30c89db13161b2435f8a8112e60cd21e5c32f04b618644c989db0aae0f2c53181830326006c4e582650c32279c36484eb082a104c12584f2879725cc3dc8224865f006c4e586cb086e276c4c041998b462b220c9c9391561060e00d8a631396096c30c80d1019e033438989db11c626044c989910aae15cc2694061903e015e39c86d08037298c0ca801b06fe272c1e58057144a28cc03080970bb60e7405d875105d626d2030c0cd01a2298c4e580cf0a8e27cc33f868110f62b4202bc01b158e006c0608beb07a21a5c05b800b019a2ffc34183091476331c350887f199a0ddc53d86c708120f4c0688a631396033c2a38e85032a0dfc37184e70e263acc6f48e5304ca098412d861904a21bcc4ed87f3109e2164250879f105a36146cc8cb9112a16e46d284fd0cb61b346dd8a611baa2ad436986fd1b1a37d419286dd1bba1a346f884030b52108c7038b03100a1c9c1b0899300b61e644b2401d9b1a216c6d386b90da63a14295854f064a216200dc9cb032a0994130825b04a2183442681830036060c426884f14c6272c132826104b60944234845508b6106420b824b10b221844d48a61137224e40b084670f121394271801d032a098412d82510f3229344b1813d080a226451382cd05b2036457e401d83260cdc00e83590d5e249419783eb004e0f9416683e700c2015c1148053040a0ab458c4193886a0d8200dca611d0a33344278d850d2e02dc0058e131d6614ac6f4885913723664431885f10c224e444781610b720c3c3c482eb08ca32e427e8cc51baa1a8c66c8ced0d6e1b3c277855908922a0c36388951b4a36ec0c9801b08fe2b4200dcccd1b0a394c1b08a270f3202ac00d805b082225942ea8198894306142508af283273acc6f48b0305b2064c44f87ae8ab3272421aca0512990d863728a268307213453189cb0c3228945198361081a106420b824b0fde207c4d6885f10c226c436888690f86264c4c689910b461ce43e988310ab224840c181650c92245c31388a914c10d8658089cb10be21844348af510be21844348863146628943f7861914c610c421a897b082a104c1258a611372249c49c888f12a603f43e189c513821f1c4ba883110f620f40a188f106c20c5257aca611372058437d89db15a2256c368484d94c6272c30c80bd016602e455d8547109a2c044ed86d109e521364ed8af489e7217c430886909e626d407e895b0df513ce4c889930fde176c41a82dd09e621344478a6095eb02f453189cb01720654130825b04a201de2a384b9109e00fc3798ad1105a218c45b80a313aa0264219844700ed2ac64dc8a608973272425c432d87de1d4419680bb011a2c3251cc799065528c61fa8a6c93ab11fc45b85a7013202ac16649d385da06cc219898e9333266458845bb905a0f5219ac097066903a639c80e90b75272e1328a61049a18641c38927122d2536355896889a3223c268493d89ae298a25ec03f08fe12f2467c04703ae07420d3c03d03ae068a052c0a5014e069a444c4e7071a2782416c47f08ee26ea0cac19515ea2982170c2e1147120663738ac8897b2ac425e42db90d2100208fc4330922047c16d401f8046007c09d870f038916de2e585b68ef31f3c4e486450ef11ebe192837713a91d1e23f89c90e3514be43d85e4897b11fc01f832684a7274c4e089ba832b298c0ca8415082622245304195832a224c5304195819a18643f9863d019e03444ed8acd0de61fe40ca80cd0c32) (ReplayFast.packedGroup 6 0x186436489db10c60094077847708dd00964dd886112b2257c48182db10d212fc3e385df050e0ac4482401194c2026c3068697016e002c00d805304ca065400e84df09ce05342248cc70d421bcc4ed882d1baa249c4278d851d66384c2958e631ca637a4130825104b61864008801b04ca007412884771352137c273814d124e2994481885f10c2226429d85c5059e0bac31f40119d0a00944dd885910c2240c42f8d99076a14ec3e08cb90b8a0ac440389b50d6e0bac00886c513b61bcc16d8869145a1f1c4ad8287097d004666680a50c7e2a0c00886c7040a2c1a0a6c927139229344da89030e91026e00e824c805700ac01681a280ef164c32d402595a2098412888b7017a007413281390c7d007601286f300a6276c6408eb314c6394c0ca8de904c2094400d825b0c1a1a5c6448a3b003a18643f6807709ea1e2c3b589b480ef006c012805313b61bcc3f6834110fa167c36487371016218c13082510c3220b44fc814d08b61f7c49284610da1007600e8a630de6276c00d8619139212e442f88fd10c2105c20c85490fe6252449d895114c2288457286450ef2133410b8a1312e2131c3298a58803b20b40528077003a25cc1b0809b049500763f9884f1b0a32041d2800b198e1a8443f86b7199a1bcc4318e6306ee251c58b801d0de6276c1fc845b033207243658a81091a02342a38433004e0d3a0e4c72f0b3e0724492843305da23520e4c59f0e461f7c4c2401d8d8e128444a8cb9120e13f432d8e13156a007203bc19504c2094412d80bd017201da0ccc6f313b6296439b859f15022494046843280ab37f46ff880f160a22f40018404804b01540128053003618640a6c9db0d922b444a4893b10c2154c42f87c705b5015601287ef14c6014c00d8195129224ec4ed86f300aa0b9c4f386d10f22066202ac3f904160152012ca63032a006c1fc826104a2096c0e489db0de6218c41680a5034e053416c82d1011a04cc11285af088e06c401281a28393006c4a383f904b6276c25c88630916285202ac48b082e01520a6c94707f22afc0a5c08d155a08a202ac41900a904ce0468067045103ee17f8a0a81a71f1c3e98a6e80ef276c03b405380a6099402dc0170022298c209845280ab0fe41668947005300a402d405380360fe40ca8a6300a610c4050887080a7006c1fc819505ca298c5288abb04b609944158533106e218c02a849114162a84029814b156501561308265032a298c530853312aa1bcc4ed8863124e20dc26f84e700360fe412880d3090e01542c484b908a6226400780250f32068c4b281fb158a1ce2069c2e50696009c229814d027204ca02aca630a66255426f84e714c2249c17589b50b8a14ec3cc886113b612e414d40538d36009c07d81c900a6015406944078892101c5604423882a052a208c19b13690f7e35c86cd154636921ddc2cd088e1f521b5c9e513e90d861fb809505be2a7219ac3d10afd0cbe3cc8630865b0dfc50f4107820e022c082430b93b61bcc185429b82c20a0a0edc1db0e75097e3cb825e84d70b9c36842459912037a111c60f12660b3a108c9270c0a29520f7c51d09ad077601080230869060e3c686508247145412240f383ba084426940e585220a8453640e394c2220c27d40c38d62088c3d387a510f625a2060ccd919d902fe3f5880114dd02861728a510141029e4e384bc81031fec1b5406780ce02041d140a1882a1c4c57f805b804e0d2a00dc0a717d60f4434b80b70016016c0ad815d0af20bb413586f31d0a3acc0ca8de91ca6096c30c852b13b602fc00d8bff0fe619ec18481b30dc2207c2698a3b0b3a338c6668335012e07bc6638d990d4610dc0c182291bfe0cbc43f8e631c260284660884f01e6335425c8d8506ee37541ef40bf8c320994530824d124e0e1c48b40a780b60bb4135826504c2186412880bd018202e442789db15a212e423f803f10c6043c051805f08661c044ea8387122d016e135805b10c62b4401f825104c222dc23f89db0972213c05987f304ca1864072879f064e1ce43cc83d512ca152427380ab09bd016e02d801b8c32065453180cd0192017400d82e7113d01762238a6105d60f9202dc265017e18643f9879f04d61bcc531801b05ce098412d825100ba105404c809b13b6016c3f9879f0e720bac36484bf144a28cc4ed87f30de626ec12789c5138225d441885db15e219ca02dc22b0b5e02343bb84b91376218c4a7847f014e132402d843305a20c5400281bb06ea0b7202ecbeb07a21a5c05b800b0d062ffc1848a3b198e1a8430c826b1d0a006c0ca8de904ca096c128805d01c601745f583d10d2e02dc005868317fe0c2451d8cc70d4218643f9879f04d61bcc7428a6300360b9c0ca8de904ca0004061841313b61ce436484bf144a28cc2f584b91376206c6c28377138a270465c883112ea201c33980970bb61adc2ce8595073a366416783ef0b721b3c353829a81c71d4442c884f15a2128443089db1b3212e46c28cb90b72093c1bb88070d6e1b3c43482db14c6064c17b8863109e361436487f30f3e0b9c2b084e709ca29841f281510d4e268c40b82dd0536257c1468431024629c4191862b041219cc1208314817f24f40c988a280bb18641358a6300360654132826104b6094420880c3017e104c0558e6306c209ac4ed819504ca158427386190fe6))))) (q (q (q (ReplayFast.packedGroup 6 0xeba15ecd8f1b420af230ac363075a138211ccce3047233821b8c02300420dc22f2c72b0e5a26ea2d2c5a50bbd09961328ddc8a2b322428a44ab999a1792088c1110955184e46e85f68aff36342bf45e58f761792307c7bb0b4912fe66084be8aff12642bf45798f6215e2306c0950f190d3617283f7069917e667b801083970a640e582dc81531034054433d999a13f419e45f78b72210a2f5c4fd1261179666a85df89fa230a2eac5b50b8737a46f845b185461fb411444679b1a119a26bc59f09ad0c3e167830f145916a6219823f10c9163e6c7858e8b37224429945939286185c3f786128b13275c4fd44418d0611022c0c17108ee1c6a10bc477042d014e1e8805318dd12f664084bc8aff210c2568aa31b4115f601a82cc8af31974409457382f609ec139423f811a08fc114455b8fe61b6c29f426785461fcc13343a386fe0e8a018c18d006115661ad83eb06a9153e51689b48a5f29840b0854287a30f4406f86c1143a0cd2293ca9111421ec228ecbff0d06160228ac81101bd13ee40887b089d705b430a446585fa1192270c70f07560ec450344d780a21cba048c2e50121130e00882728713115443f42af8712220415744bf99aa27ba0b1c16301be1b0450e8856897b030464486c100a631bc42b40438d3e010a0bec44908aa1a8443f817c8613030418444ad9b7a1bf2255cdbd0e31129e6de86d287bf265c1ef4499932e369a246c89507bd119e44a8da6874b0e946624461874a331a005c3a5001502de05b8cc488ab02dc6634449816e002a181c3030c991106181865a88730c0c66143d187a216c221ac3d10d2d058e0b185b0827f04fc0a9815113b615ba203c8f314c110163088aa6840b05dc10241ef83de298a091c49502450ee609e871483270dfc0c94035860200d200eca63070a0072080c2a3012e040433c43b5803a298a1bcc5db0ed61c0a04dc2fd0135010e350804282fb088439e404380861cf206ccccd09fa1a8a060c1630d2d023e66684fd0181012604780d9066202dc1bc808f01b20cc405b800b02fa32e466286a10d6e201c02485ff10de1da43b589b486f3333420284fd0d6e33b466c8cc5197206143b0875f136907862f08a3506cd05f6446808f81b20cc405b81e119ee13141dc88df02c62ffc0be817514c613b4223808f14c22514449836081b3218c63780d90d2e02dc0058379080e0de400883b514c6147c383440780a6331c35086b710fe201c65c875718de1f243f68818880b333400584fd0d450ee60058cc70d410ed61bc8c6f01b21a5c05b800b080e331c35086b7100e21fc3ae8cb886f3036434b80b7001631bc67b84c50d42331c02984070e7e298a06cc0d902c62ffc0be8a6318de1b9c1bc83a51902058c5ff88670a3e31bc4e48a8a86f331bc4a8800b03ca333427e86a30d6e33b466c8cc519721d7c3b089b483cb1da43b589b482fb02cc14f863881b307840b6817519020e9400581e502ea31bc0be816317fe02cc13180d907ba0de421c40d98f9e1fcc56480d914c1079667b84c50d42331465c84fd0d463334531816317fe111c04782cd06c2170c21040d982c62ffc44981e505d21dac1668a63070603620f2c89302c62ffc531844701b21da44da41e1860207840f281e10d2e02dc0058301001a33dc01a8c81191228ec66386a10d6e201c43f888d197107962628697016e002c00686a1198e1124029803483c30c040b18bff1095077e0f281df03c20a5a1c8c6ed0fe6129a1bbc27b04d10dce2858338869f270c2f2434193ca166a192c5950fe61eaa15ec3250d0e044215dca6306fe1b8a158c51f081a1382154c51f108d099608884411546198a0b2c1c902ca19da130c21d0f3a0b7212dc6110bb624fa128c27b0ab502064a18080849b0b3401b8a84842f0c1c28e846e840b106457b41f5850a15320e4c8330c91066633f87d71139034e3e3852f01a5065e6fe88f11bfd06066cc85b90d9d05ae0fa8560829b219449241338cd619b439740d981660a7c44f809507ee0b645248133014a0b4205ac197033d01d653080750505029608480450209026e1f783728093237c1e88beb0092298c0b18bff06fe298c29080b505fa0f7421c40758f3214ea038c16d0959018e06c800f14c1012653188df07a22fac0b18bff015e018c198807101be322464088df07a22fac0b18bff051201d44ed87cf0de6012203ac0b3054a0602024c3d117d6058c5ff886300920b340b585ba80c7018c46f816306c22ffa038c06311be32541168c9314c20f445f586290c6a190431d816317fe200c404875507ee01c449c8917129219a449d807500420b6409b80950a4e18b42fb82bd057629ba03acc9519261d541168a610c8218ec14a8a17053101c60b18bff00e20b6444f40718512058c5ff83d117d618ec32087bf192a324c0f688a1052a022c1fb88ff073a0b7c03887cb016601d44a2875b05520eb428683be80e32984411808b00e223fc27383b90ad5018e4498a6080a732042f982448087201c110402584f60e4200ec56115b212aa00dc7690df500463798a63003a099401288a30706018c53080110f32218c00d80ef14e9006e04d8a61003a09941c385f900a6276c00888250f32006c1fc826104a2096c25c830b00861abc3728a26804b29844938011103a1e64132801d09be139c02982610036) (q (ReplayFast.packedGroup 6 0xa422946d385121fc230aca5d0c2a01bc3f289af152e1bdc32d83fb062e280c344448389060d741aa46cd85461fcc3d64587901a39e437b85870d99199650c851286af21941ab457b8cca39e42bd83c88d9b15ec33283c88d8f2a840e246c18d8229822cbce790b2d0576530815b02ba249c157467f8dd619fa32fc65f14c11b0e00f811e8d6301bc35846c1904623d43e043d38d062ffc5f5822119ee223465c86c107a631ba360c303047d0f4e3f783d28d7313bc037868d9be219b44d780f7152e19dc21c86890d191ac637587e50cb626bc1fd8a970d120c5a350cdf10cda26bc54b81350cb60fec18b87590d111a7e0ac815f0d3d1a3e0ba8af68a2b12f406085148b0f39fc2c345979cfe165a21cce7d08711a2673e85868cd7395c34444999b1e12622bdce850af5196e742865a8ccb3a143474657937a19aa253c4a70cd513be277866a8c8726f436a45ad894e1b5a184c3090b59132e41484ca81b32b6406c430f90d20c3a136c51f04d913ee3798a3e80ef13ec03b453d84f61fc214bc20308f60a5a297c02f0ec60b32289c92d138a14f21fec14f0922233a170c85f10c21fb4305896e80371b0c00d407184f6249c211822500e20ff4125886305c10cee42f8a610562174c4638394856321845308927136a171429742af86762982136c40d0a25085e5308a1b11162b8a0fcc17b042d012e500809107ee10cc0258446819b147c14f80cd055e09b40fc82b086f7324c64a87bf06f516c62d881828c5f148c2d441d39006074c35444cb93fa18ba023c0470995189e4188a5281bf037c029451385fe212212dc6270b561fa439b42258c02182c28941698fda096c1124145828a05a2314c2e500b118662e68b1a8c2b16e4421425f999a2fac5ff830904bd181e1848cd48bf723ac1cf4337854e0cda2f7cae70f51074e0aa815d03a5097e66a825e84ef039413b8a6c8bb314842ec4169827605a22d4c27b0b5117662fc86428b5300443ba45a593c622e22c6c2ad18dd153e13d81950c0d149e40f892a833b31bc1848cb9033914764a187a8899f235c4698916803300640108771155617ba260c8a1084d1106172887906a910f6172843c80e309ec038404b8952012a21dc0b70cc5107e2dc884285f31be437982f88097012c25843ed8bb2134a1c5c7b306710abe1c582ae81f31d4c07c43bf860a291215ecbeb05790ebe213833887532fac28e43918b3e15ba1bac8050c4e0dd21a0ccb9101e2c0c11c852686772c4c16e431f84f610ea163c16101fd0af65ff868300ed08fe27e89ee844b0e441a041d799721f943348dfd1bfe203c6f888fb026e377419e82bc83a70b7455c85d90c0217ec26041d189fa333465c8beb08822a420d4ce59083d06762ef85a5108a0c0a0a4c9c90dbe26ea09ac52b0ced02ee36489e50b3a1fec25a4053886a014a041c08314c50266230887e8107218c0418a610d42128413f816d14362164430803f026a147c28b850d099e0a74138861b033a06a44a783af01321e642a480bb068e09fc0b68adf129e11fc552889b0536282c0a483e4835307540e981bb037216a4492419d94c2066c21041498d6a151209ac4a104fe1fc206cc41708320efa041ca6109421a8413f816d0d62145c2868863109e217c430803f006a286c14e82710352020c494813503aa074c0a481d303aa213c43182eb0e2e26d40ce819b01b105262238549029211fc4d38629065204f42d4819b0cae153a0a4c1d703a607640ea8a1b05be0b1c55487990cca023444383a903360fac11f8a06826b298425086a10d62145c286886310c2213c50d816d04fe0a7413881a9010624a401a803f03460ebc23f8799026a0a0c3de858d06b20cec35c81d10292111a0d4c03f04fe05b4441889102c20bac2a482c705aa1e641d781d503b2074c0eb83ed0e1d020e25086b10a421a840b6827f053a09c430d886310b200d401f850d0a2e298448b83f912860c7c23f86290146047408781a9088e0bac04189b5033616a430c8224863f0a7443186b1109e298450d8035007e143428b816d026a07540e981a9088e0bac38b89b5027a06740cd89630b5228e20d4c1d703a607640ea8614826b0a74350886310b2298450d8035007e09fc0b681a9075e1e641418a0b0d5e1ae422382eb026a020c18f89b48d731a8425086b10a3e00fc5308a1b02da09fc1d7879903520a74138885f058e276c2a48247026a020c18f46b1894209fc3f846a38f320eba33fca971d0a19fa1dfc549077d1a86250873f0d351a7e4a1888311c11a6e4e48ace87370e6c6f4469787ee025405245898ffe25242c445879d0a161a34ace7d0b2d0c7e168819b063d1a3618b83c88d0f37c42dc850681bf204406f467f8cb639f41fd8587062d19ce72b8672867f0ef4704833e8837381c20d441f883e39b233bc9150de919ce48a8e6c8cdb37dc706466b9bea1b62334cdf51c19112622486a28cc71124350465b9d661bfa21cceb30d290c5e759899c80630c5c018430386120c0a01ac00d00690c261e8843881bf0c2406f465393b61bcc4dd465189de1b5a326c943148d0fb63328aec81b316a4194400b80160362086c3ed02190dbe50d8a930e720dba320ca9305b918ae3b382cc8c4f158c0cb86268c5309fc45b462788521d3230cc3991511077616c81dc84471fbc11143af957a) (ReplayFast.packedGroup 6 0x10241ef84670cae394c201892704f6218c545882d017e1b14280820108b204d438285bd052a0d8c03186ae826b1a0c6f480730b72213c6c284fd197233345f580530f6a230c40985071be2394c640852b067e076a05fc073151627144ed882d04a637a46ea85b9109e361427e8cb9199a2fac02987b5118621646cc88130a0e37c46408c6f066a10d405b808f13de15fc53081d703a20ce433888d90d06243c485843b08120f7c23386571ca6100c493886110c626d42e2853b05321e6414d86e508ca0a5419f8135081e065c2b180bf0e4d064e70989af03261be4144829f05f2025427d83610c6e092c11485170a1a152c11882971cc6097a0c9cc8117d631bc19a807309fa32e466680530f6a33dc4618dd5086a02dc04789ef13b6213c6c2857f1bd229846cc81d71c2616e44098507087610241ef84670cae394c2018289053e02545408e131bd204cc0c98a011cc61a32144cc8117d631bc19a807309fa32e466680530f6a230c6ea8435016e023c4f7884f1b0a15fc6f48a611b32075c4d785b91026141c6f8843b08120f7c23386571ca6100c2958bff03a20ce4338897703b508061bf83ef121604f44af837d153214ec191854d04120d8c1d985348323080409a40bf817e0642143c35f007a0f6a137c7f914c217343e585f5031217241e785430d020dbc473887a84d3333427e8448830b29841b78a1b0c0501ce039886110be29cc0c24265935e076a12fca9712f206a20edc6770ce6076a0a1c67d0b16050a11dce6302bd085e03787e5135e07de729852b0cee2a5c0edc65b0d120c5c1e441a99ca614ac2c341358352394c295813503b505264ed814883b71a24335857a839319ec1f641ad8b1e09920ccc5ff1399063e2d6886d094d05ce290893d02be1c4c7314165924e1814259821082b7394c34640d586c22a3a061c4f311ee1aa2039c07314c502860ed872e80e71a6c67b80a10a4203540ab815b09e2298442c8d990b72213c6c28beb086a31bc1e884550cc6131436788931bd2384c3418dd51ca6286c34883d70712088453c884309de01bc0398955114a37fc3f289af0cee196c1e483170d122a5c3398e6312f228046f8825f085901ce5308a1b0d221e640ad815706de271423f89930d7e0bbc2ff892710b2224c2e6897f10f2150c3d189491276218c35780c30dca188c03982d10852023415b85fa8297063c39d40d58bfe298450d821710c203544478161060a1b1448e86ad08b2155c3bf8a7c81ab2984050852107ae286c2ff892710b2224c427850d0a2e276c2e6862d104e25fc43c82990f46252449d88630aae1abc53e81c905121f743eb8041136e03544d387870ad9035649d894904a620b453786e506560bd447c82b706ba0d6c47580e502960e9c105823b05a20e0c4a28a56814317fc06a80a101eb2984441889309da249c4a18a6114362c544f082af01ea155c2ee816482bf394c295867e81eb298444989db0b9a155c24f86470392164431e82890aea063c15186cd0fe209bc06786f9128a1cd4000850481ab1a6c53080d5124e17fc05089db0b9a03d41fb829f0a3602544b3802f06c2066454083bb128a09bc1448a7d03121db4340865906de24ac48b82870b5e166a07ac0d5042e298450d85b9124e384c2ff8c6f1bd20284731868313b633dc5ff8173111e0c141e08d8501ea057c2958e531baa29840ad88050519057e0af8c81053a20520b9cc6f17d610d41e884550d062ffc184866319ee08842048a61143614ac72989271c2617346ea86670c5a21646c28d99030229e442184ef00de1bac32d83fb062e1a2454b89af0fca19a46fe880f1be223ec09b850710260f1c29e8c8081eb394c53085cd19ee0624369826881ab17fc0508a610b9a0dfc27682bb09ce0bf41f789271216199c41382990c5a06b42ff89db0cfa16440c481c9051201040c780d5078a05cc3de847f08f611f44ee8aef04de0a8408080f5074506b60fb867b035a134c483428d97d610d41e884550d062ffc1848663044210242468a5d00de1bac32d83fb062e1a2454b89af0fca210c2bf8a7904be36643fd85e882bf2fac21a83d108aa2ffc1848663044210247298e6313b629842e68dd50eca3614246841102be208c402856b051a015c12f83d888232fac21a83d108aa0c243318221081229843b28d85091a14ac7298dd50d520b741e386910afe22942778dff0d610f66233861484d332045f5843507a2115434183090cc6088420489db14c217346ea88090cfa16442c283c7039236141ef857f031e13bc03786a10a0e163c2858ccd0d921fec39841f793b60b741b787390d7e11fc4c286e500e6244a06ac2690df20352050c5ff0141035636687ad053a1cca050ca610142173406a41d383a617bc35440d594c2224c27689db00b620ac15d841509ce1d44366863d1106249c4f08a9f01aa283c46588c90d7e262a050c5ff0d362164530810b124e0b9402d8a1b03ee25541c28827122e251400783f9014200940d786d483ef042c10b885914c2249c172805b13b614cc2b0886b086e09ec0fb81ff0fe202841fc8917111e0c1441688990e26024c1138a451335028610580a100490f5e345841082170494172805b06fe20ac15d84ed05fa20e41f78415021608bc1ce875102f2025c36683d715de24fc24183d8824b123c15081248dab))) (q (ReplayFast.packedGroup 6 0x12c2c48de90de6194c430825310be271416d87c71ca616ac52e806f03ee26bc3f2884307a629e2062c04b0fde298449385ff0b121bcc32988610d92217c483890b03ca0b6c3cf881f10a61f9c4da895d12be1a9c54c82dd080e23b4069407d82da205413a82a7039e07340a640779bd22fac21a8073197202dc5ff868301be201c67b822108761cf46ea88590302366463783ff033a184c27785b9018a37a45f5843500e632e405b8bff0d06037c4038cf7044210ec39e8dd510b206046cc8c6f07fe067430984ef0b7201dc2838df10cda33dc427807d084a07da062ce13109e36646f48d851026141c6f8866d135e10940fb407d9baa29846f4868317fe01cc5f5890111b2203c581807d0ce22284640838a80fb0fbc0258dfd1bfe203c45d88fb023e2c340ab82e713b6015a03bccf700e62ffc5f5868302460674409884f1b09012e4278a6300ee012c2f1860d018a2164431804b00fa0aac3c0843307ee014449280ed13b6121424a81bd0ace12e408a828680ef375453080c510b216e46c28d9900e632e466681350f6a13f45f581230d062ffc03b865d1026141c21a80b7011e27bc53c88430192224c6f48df10cda10ec35b848d031e384c4d7842501d2012c14e40e98096224c6f48e1310b2004434d815b01d2398c18082fb084618aa074c16d0f0200640ad8e63084624d43b386c307fa09341cb82d108260b5a064c5211baa298406288590b7236146cc80731972333409a87b509fa2fac091868317fe01dc32e88130a0e10d405b808f13de29e4421804b0032077445085d9067a0ce4342866d07de0bf421d86b7091a063c30580c90b6a250c480842503ee398c08f83e70205032653080731baa21642dc8d851b3232e466681350f6a13f45f581230d062ffc03b865d1026141c21a80b7011e27bc53c8843009600640ee88a10bb20cf419c86850cda037421d86b7091a063c6f4867111b2109407440c580960a7453084eb04f605b4138814f018a03240258851012a0fdc44983ba829f37546c28beb086a01cc65c80b7011e33dc11084fd199a012c14e81350f6a230c2bf816d09d6384c408843b0d6e123453081231126216419e8de9035a0ce43c084ef0b7237c433880bf0cd22364212814f1cc60ff45828190829f0da40d4412397d6048c1ff413597d60f44091c14918dd03a61f7804b02460bf41bf82f7127a057c73189ff029e016c172841504b20d5c117404b909e012c53140bf9b3237a46c284fd199a230c2b2813481371f943348dfd1bfe203c6f888fb026e15e4283404b809602fc3058ad1032e148405f804b15a2182c0cb809b00961a6c05f8a6110c6220c42c854f02ea05aa04dc0bf0096241c26c8ad1138a182c0e487f301d218f40b9804b017e241c26c8ad10d360dfc3c4809a832f29841ca89271106276c267833b118e236c36284e882d70fcc49e816b0c6e022400a80ab08660a0c169417394c2276c58a8a67092e1b14158404b9bd201cc2dc84fd17d610d465c80b7011e333402987b513de361405f88591b3229e421d8409091a375434d841f0cae0c2c7298173009605cc290404b9c2601bc0cb80951bd2097413185170a1a022431b82030fca26bc0fb8e630a96012a0b9ce5300e613f45f58435197202dc0478ccd00a61ed44f78d85017e21646cc8a791baa107c0e98e531bd201cc2dc84fd17d610d465c80b7011e333402987b513de361405f88591b3229e421d8409091a3754640869b18de0cd420f865714c20dfc3c483ef124e242c0b987b10cba204c2838df10cd2100c483860b13b600443668683068a080402d841505ca082c3cd89450e2612a456942019cc607dc48088d91bfa37fc40786710672109c5ff829f065a025431b8a8105ce22f44c241d39c26065c1b0816b812a004414f831f04520e140b58620832f37a403985b909fa2fac21a8cb9016e023c66680530f6a27bc6c288591b3229e421d8409091a195c037869b18de32042958bff057a1a0c32e88130a0e37c433489af03b625dc4bc8671101e2c0c260833883270bac15841738e0a16f41b186c10cbe1aa205fc69b017e298444980bf14c216d403984fd197233345f580530f6a33dc4618435016e023c4f7884f1b0a119c2dc88591b32204c0888dd50a0e1f346408c6f14c613b45ff81d106721a1448086830a42243c483843b08120f7c0c78e530806220c295837f0f1227840e983bd0836076a04dca61110627844838a63124e217c42c884f10c611fc4e289c1134e026c3cc80e311ce2334313409b8dca0a0c232809b0ad2167c151813f134a15c209acde9026902fe05f8a62826b25e44bb8341142102fe6f48dd500e616e44278d8509fa32e46668beb00a61ed467b88c310b2366440985071be210d405b808f13de15fc21d840907be119c32b8e53190231bc19a8a6103ae100c0c98de91baa01cc2dc884f1b0a13f465c8ccd17d6014c3da8cf7118621646cc88130a0e37c421a80b7011e27bc2bf843b08120f7c23386571ca63204637833514c2075c201885f09da14845ff81d1067219c446c80bf0df20c141bb82e901a205ca05fcde91baa01cc2dc89db109e361427e8cb9199a2fac02987b519ee230c42c8d991026141c6f88c8118de0cd421a80b7011e27bc2bf8a6103ae13b45ff81d1067219c446c837f0a421e241f7890b0876) (q (ReplayFast.packedGroup 6 0x624020873906de09440d089651356208c2ab874b0d7e1402039ca6108de166c03a405d8cfa16440a5863280a71454230404b85da015a021c94100222ada016c86314c600b41778a61124e01740218053003e182c530892700961b9c3e784f509720d3c4308161136a0ac442f89d7042217140b2896f05660a643f18a1680a7182c025807313b61b24568830b0de61fb413d87c50e6e04ec0f1850f0082195432482331615010e01680430d36007a021c05d005a0bbc0218a611106276c493804b0ff6224c34f8521055e13ec4054043805a01746ea804300ee0172021ce1310b237a467b8beb086a01cc65c80b700a6010c40382210b7a320434d8c6f066a013c1ef8d990c2613bc2dc884f1b0a204c2838df10cda26bc212807f1cc607da03fc02f01221c4c06a405d80ba00b434d801e80bb00b453085b917d610d40398cb9016e2ffc34180df100e37542de843b19021a6c1d48c6f0c1e13fc11f840907be017442c80c5026a213c6cc8e131b0a2374064811f1cc501766ea802d14c216e402e8d9900e632045f58bff0b7a1a0c34d8c6f09fe33dc3d987090a0e32e41d48435016e037c403860f047e10ec20483df0932184c0c7852b109e0ce4342866d00fe14847098893135e03a42128e5303b501fe016805d14c201fc449808080ff375453085b900ba36640398c8117d62ffc2de86830d3631bc27f8cf70f661c242838cb9075210d405b80df100e183c11f8613109e0ce4342866d087610241ef8499031e37a433888d9084a01fc73181f680ff16e402e8d9900e632045f585bd0d061a6c63784ff19ee1ecc384850706721a142ff852b1ca6076c074810b1c2501c64ed8a210dbe14fa02ec9d9009602ec1b586c90ff6167437c873104f61dca016c69b0059013e30785de805b29844938071009e220c121802d14c601743fa404f805a01c442c805d00a20fdc076807314c6004413d82a502da09cc1fb80510c162b443a382d10116013c082807f06c501760388a61124e012c56886f30fda218442f87f700ba11cc44189b5061e1a9c4ae8afa80bb00b4038885900961bcc4ed86c90fda135c0178a6107ee03b402e802d07ee03b453184b105ca157415f820f0326111a02ec04b10c2079437986c913b61fb439b885f0c1609ec1858ad114c604cc268808706fe0172043c30f027a256c1be898508960b42038c02d14c2298c13d808701a60894089885900e20452089ca61010e01cc13d80d302da384c5f58435197202dc63783d1100e33dc11080430b72044c01688590699044e42c8d9903020154089411594c2249c430885f009628d4267833b02a2276c56a41139ca6398c6f48dd5109e361453c884309de085a069c08714c2224c5f5843500e632e405b8c6f07a2201c67b8221008600b40438859030236646f48a630b7237544278d8514f2210c27780d30a1a145c089802d005e298c048871301a9044e73185b91baa2fac21a8073197202dc63783d1100e08844278d8514f2210c6f48e1314c2012c08a86f9029a1f944078b0503be0a5c2198112829b26bc21281f6822b398c6f486c913b604544c389931176394c10b4115951627141298e631bd21b244ed8a3304b61f944d7842503ed03561b0852e81a700b413d8a630d4a05d406a4087805a01de2768a62805b298c530802d112601dc290808080ef00b4043804a805b1a6c531811500ee398c016849110b2282c5828beb086a01cc65c80b717fe1a0c06f8807087631bc181823f081206046cc82e50b72384c6f4804b04f605b47298a611baa297403780d300221b24430830b03ca217c26887e7027a07143638281036e06e41fa8ab709ee14341c089e881a701cc5ff8beb0d0631bc1ff8cf7033a32e41818435016e037c403823f1c2614ac6ea86130fca26bc0ed89791be2034c2834115805a01dc73188591b32384c5f5868317fe01cc65c8435016e037c403843b029a2a5408a8d850812123453c811e829b2fac21a8073197202dc5ff868301be201c67b8221005a21646cc8c6f07fe067446e843b0e7a0f7c7298c810b72384c6f4852b1baa17dc32b884f01a601bc2838df10cda03a4132411f80961fec36489db0de61cdc3fb8073152a361442f8ad1138a1bc40f2830b1ca609ec6cc8c8105ca16e42ff858917d61a0c6378de90a5629846ea892709a20dd4421830f136a190c3f2813d05d601bc4d7889903b6111c4bc8df10a0e204c27f8c930f7e07b4092814d0a1a098c1dc894b023e04da0a6c56110d60bdc272855906f5047e1d68a5a81d337a44bc8977101e2c0c33888a1071500b61bf80771cc60fbc2948859023e148403b8e6306fe14a4219883907de0b94025827b10b21fec4858acb06a610c4031859f14c20fa416887c5050600f401686f90d4501de0748076826b012c2c985ff0fde147439c85e10cea2b842c48a350de6194c0f281e10796094c4e285030c11048e08f826b161903a60748a6281030fbc1bf808081d32984449837f07de21642908081928617fc0258a35010203a42cf82e510d60d2a08ac07317d610d465c80b717fe1a0c06f880707a6012a081c9db077d03a602589db0d921fec3cf852681a7204c4278d8480ef1a6c6ea8a610b7221646cc807701a6031403b40d39c26213c6c280c997d610d40398cb9016e2ffc34180df100e10ec35b86cf0bfe) (ReplayFast.packedGroup 6 0xe1c22e82830f32258c4d4407594c20bfc03a8a630a3e272450d86b312c61e64238892f05420a44531851f00ea1e3c34c8a3680eb29844128a1b139e00fc23b8873027a271c4b140738e8a1cda038c13d149d01766ea857f10263754343866880871f342ea866c808309ec0bd84c30b3100a600e8a611106249c0168a630a3e224c2ff805d030a09bc0ab8029019a0102014c01d14c2286c4f0802d0a460c1c4ed847704da2b3402180290c79010e53085cd003a010c16e87850b6d01863ee866480bb00b44d4404394c200742ab864b092e132a020ca611436007449388830bfe2bec07a867d0be9007600e8a62804f18bc275401d805a147c5308041004e00741704027804e22140164041805a009c42c804114fe0f3416f84190839010600e80270086010201ec03d03d60692021c02d110a1fb417f845b068a0e141c18072808301040168027110a007442c805d081a010a02ec02d08ee0bfc237817f02ee111c1a2404b808a2822021c02d05fe0fdc35787ed0d9211dc4ed84fb08d609ec02184d70e6e27e41af834b05a20b9c0254041803a009c01688850fda13ec3fb403790d20b1c167402794c200dc00e8027005a249c2ff8a2105fe122c0c3805d0832103402089890e72139c030837f1122111c48b804d0fbe1b444d64061805a0ed202ec02d030e0ab413a8645124e17fc510850909160cdc17f8589139210ac23789891526160c0cc87d909be138c2aa82f109aa15b44b588610d5622ac4588904808300b420c84170c8a14242c489c90bfe05642c184050fb212dc3a88041127613542b686ab13690106493850902b206644e485ff0286245c0b088ab115a293201bca61003a009c0208859005a116c2348419082e11dc2c0803704f6154402e83850022093202ec02d08b611a420686f313b61fec36485890bfe00b41da84e700c20fe449d86af05a20bb403582e70da2015c2d1805c80c3276c3fd802d0f3e274c030873905ce01c41f7806b024501c61f286a71352190201bc02d02e211dc2cc81b7039a06944928037063a111c11e82f700f9010601383cd0059009e0138a60805721540b4402780560dfc448802d003a009c17f89270bfe28843fd86c90082276c36f845b13d6245c3fb859f0fbe02a2020c9270bfe28843fd86c9085627244ed84b50b221332015c01d0ff617fc01389270f1222fc0384027805a00743fd85ff08ee0bfc015802700820e141c188910ef6214c0398547006e069403b4041804e007401580410a66158417b84e500e901de01687fb0d9200444ed830d01f2167c4e8882f0efa093c02b4073805a1dec23b89270d9210ac4ed86f300e61cdc40585cb13521c7203ac02d05fe1fec364801113b615cc14882a110ca010e379845b131e1cba013c01d005a11dc015804105fe249c3fd86c90bfe1664190817b04f6276c10f820500fe0dfc1c283831122111c013803714be22640d280f900ea00b417f845b008601dc48b4075805a11dc493842b14ea01cc07785cb0f3201d203fc01d005a00ac020859905420a4417f89db0a66158417b84e510ca010a03bc4330fbe012a03ac73912c9010e016845b124a167c4e889b080831fec2ff893f128e27943ca84f8803b0074016829f02f6010a015c02d05fe121c252840d00b60e1453a401d805a007414e85a90b310076015801d14c100a61518b08803b249c01682ff0bfe276c36f86450082139c3c4842b1426007415d889108d6116c2a38859122e0fe449d8949098e140436580750ee2009c014892507320bcc219407584ce00dc2f384928083142436f89db139217fc4938a2113122a4c3a084050a021b144da402b808200b41368e6313b609ec0bd8c6f00ea116c03b80110ae60a4415088591bd22fac21a868317fe037c22a887f04d213f46668cb90f6a27bc20482bd0cba0f7c6ea884f1b0a15fc2778a61005a11dc63782ff0b7232041d4852b1ca63664409809b0a0e100c6f886eb00fe1bcc3f9837f08ca037417b8865124a167c0158a590e5e27e436585f080ff384c4d78a9708720fec18b86951cf220344bc89771bfa37fc407867111f604dc1d7407789fa37a40168cf71232384c03b8d9910b101de2958e5317d610d43418bff01be115443f8269199a32e43da89ef08120af432e83df1baa16e464083a903a2126442184ef00de1bac53081d70e1226bc2838a971be210e41fd83170d2a39e4406897912ee37f46ff880f0ce223ec09b836480eb29844938dd5008200b41368e6304f605ec23b8beb086a1a0c5ff80df08aa21fc13484fd199a32e43da89ef08120af432e83df05fe16e42958e531bd20e1c23787a1085601d424483230a9a01dc49e84df1c2621642728d99052e184c52e87e500de26bc3758a9708720fec18b86951cf220344bc8df10a0e204c4278d8480ef049c097812b15de004413b404180821f6c2ff8a61124e286c2c18a211311010613d804109421fc2020ca6114361734493827b005a05ec23b85ff1bd2276c2dc82ff04da01cc7318859008213f45f584350d062ffc06f845510fe3334637860713de09a420481811b32298450d8dd5190214ac729802d0f0e1f2c30f8cf7123236144618e130c26204c277850700de37c4375866d135e2a5c21c83fb062e1a5473c880d12f225dc6fe8dff101e19c447d813706e5010653e86190eda)))) (q (q (ReplayFast.packedGroup 6 0x118c4b6842b14c903364e98342818f298406383f9124e245a063c84f06b211442d380c714c611d42448a61055a26b44d8885f10c200141a9859f13a21fcc2ad856f00da0254066410b88ca116c0f7410594f22974421806f0fca26bc0fb40c385fe030a081c2850272244203ac92907ba01d2080c5470c7d034e16082cb01a5011e17f804681f705040988102805300a432d40f9892e14941cf407382ee01ca05fc0f9017d035601f80d4806f187401b4025804a16fa014c31707910096012802881f3009401440f594c6009a078c2ad15b903be4a185dd0abe19bc15186388137375463780bb17fe03146c28d9914f2210c65c8ccd02c61ed427e802d050a29847298c8110ae002401387b10136384c32e8403135e204c54b8507035237c405f897919ee20141858ac5033d03a6286828a81bf0a7428840bf8b7236646c284fd1186204c2838cb9067a02fc19c85b50cc1035625489451245034e1628a0c819b03b4357859f13b612042d88231046e290c1d580d2818710cc49240818172020205dc025005101ce102891f0d9601ca033c4870c5101060138a62805f122c07d400d9392030a004ca61001200745318027112500265318009001a004c00a807915190026431884f0176002405d884f10c60094530827b0f7e325464981ed10122244441890912060104530888311220bac01783f7059a0b7c03580cd11410106020802105da01ec14a882301be139c06e873900ce259410440418f7e325464981ed1142132416c867b09a6025c1d0839d076222bc23e80d080132984013892700821bbc42c85f30f7e3254649874f03da1d542de8879001221e44938c9519261d3c3aa88031012139c06a85cb0c76189416e851312fe208c2bb8407129229ba004c009004a28a2004c8a1099210cc35785cb05062b0c3cc89c5001218c206fc0210b7a1c1403240dd89ca138c06840cd91060b64448889e80131bbc01f85ed0012277c41685b30b4e0f841f18a3701c2290c0f440bb804e21845308161136a171442f85d3124e245c06e884f10c63254649874f0eaa0ac406680bb1292285a06ec3f914c2249c4318859192a324c3a787550b4202ec06a8949142d03562f9853b05321e6414a82830d5d033629d82990f321f4414a406d8ba217040364091928a00fc2cf87210e4a16ec491406d836619e447e8782808317cc0bd827b007e009453085bd0e0a024403685f308ee0bfc53087bf192a324c0f6802106b2132406684e714c6147c020884f0b4e22bc07080c701aa046c244885906a903561f183e1146e290c25740cd86b20f8c494817b08ee00fc18d82ff14c6147c30f85a7115e1e6406381fb1106224417b80d1074d024614a809109ce0192036c2ff00da2b6c427406d8be605ec13d80cd007e009453088a1052a01ec531851f0122139c2b0806d01e229042a440d394da28dc1b6810c81a30fac518409b9baa298411c809a819f108c09440a98146095c29c4027868e009a048ca9308b211e418d402794c21484016802700820a8c13680d3003a0374048819501a2180406789190c7a07e424b80ef0f32037c2e580a9003a148401680290082065448c827b071a20ec3e0813909ce0832054c3e914e10246016801d064202a406a837f0121037e290801d005a0b7426f88890d3903761368b1481ab220c0ae4047808e0b42013c0270059034e06986930059034e1f882fd1365031627e8ccd1972030405b808f0189033623b83d48193009401440a588fe271c4e4803f014901266c285b900921b3a062c163097d02160a0808481870a1423f803f0e2102ee47688ef0d5102d65368a0708f60692052c329086604ec05180b504110246530801d0ff22c5437989db0bfa02a439c82dd0122299c51186c50f122a4c4f089c5014a115a045ca97011502a600e85fd11a102963f9801d064a165441882b5092502461e1801c811710e44068597062e0f22043cde900b9021609889f681071c242dc85068067276c1718391006500965318347004901fe0f5806880fb1b2c280407784f22c3a03ac8830485009601286f30fe6217c4308a73126d0186131842e804b2984449808314c2286c5318087004a01dc5ff84bd19ee320403a8c6f10ae12ac03085cd00fa255442785ff1012200c64a89db10c201fc53089270dde1c7c3908161039501fe431882d120605843568459052a155c457890d09a501f6530892713720a642a189491276030a03ac0750d35009653088930049014e059808a804b394c7098de91baa33dc0418a6300ea021c03b8bff018212f40be8c8100a621fc11083df10b2366430984ef00de16e434d803f04fe29844ed852b109e21846c288130a0e37c403e866d1cc626bc09281db12f237f46ff880f160623ec01285ff14c2249c1728a1b0dde058443c882710c6269c14d836f088201642c8867d086615a429a810100fd009641680250a1a077c0cf810f010a07f40ff81791456104c546402594c6016c01280b90a9225141ea407f828e089a03bc0b3053e025431b83f700fe08a4052838500ed022e14f8696810f29840cd8420804b0094040c3850a6101fe059829f06c21d6a03ecde91baa1ae203bc0cb049101d65318075082e106428f846b13d901d617f8a630a3e298403b8a630a3e01d40c6818b088e228a03bc03f08ee05ec439846f027a) (q (ReplayFast.packedGroup 6 0x1bc4d7823b0e2606bc2294051800e1a6c0168cf70bf21bcc185800115be05b40db899e800f29844478e53000e214c67b4007909e361442c8d99017632e434d8c6f066202dc0288bff02c6201c1108a790c22176c3fd85b9005a012428b850d0a56009c709827d001200e46f482e900c204b4097812b014e218c016803f0a2e143413e8035052605b405281d5023a0b3423f85e50cf219bc0908af90482001a053cc810002375442b86f90de6210c02784ef010e204c03789af0a0e076c6f8897903be0394118863901b6001a030c0510c22176c3fd885905d21a6c431850d004e00b413e8a610176223c4ed8061006a029422382cd015a245c33787010e561794053882d01562b7c03f86bb03b20342030c84f1b0a21646cc80bb19721a6c6378331016e01445ff8163100e088453c802d007e16e402485170a1a14ac0138e1304fa002401c8de9190200046ea88570df2210c02784ef010e204c03789af0a0e076c6f889791bfa37fc5758297076e018405140ad806a007c22382cd05be2be41af86b4814b145c28687fd036206ec0dc868f124a12ec103407f806a258456f82cd05be2a82028c859005a02cc17c83f7005a02cc34d827d13b600044168863054a007c028816d034e03b408382d0807329840138892802b00e4084807e8003218c42c89db005a274405a8d9913b600b46ea83e10012320434d8c6f0662091453180e9151611fc4b0803f004e09f436489d10a02167c0638447015a005400080a50e26084c02d86bb05aa0c6449285cf03ce246c2878255027607cc08b40a59ca629843648a8b138a276c129858904b61fec28080fb005a0f0402485b9190202ec65c83a5100e384c6c2847f0d36398c0528de914ba01bc0fb89af0fca210c53c822119ee185c0f28401045a154c161893b01a6223c187813d06fa0102056c9db13a2167c545802d0d3611fc4b080ad14c502d62cf80c70d92276c3fd802d1516029c39b869b078211fc4b0803f14c61f142cf844710c60ca42d980ad01561aec05a863e819710cc1a9832b008a0b2416840c78602210205ac35b06ba03a413e8517048229b40f3891b0a1e095409d8116815b00b404080d4814b2984016888309ba299c24e82ed12b2255c53580a50e02038a04dc6ef1369024609d89a080f337542564063999a17aa030c47b0369010653180bb005214d4530851909ce1fcc01f89db0de6218c416804100c2018c057809506c201e44ed86f313a21b243c8850110de1c3404840798a6e0a7a031c06100c61e443ca886f0c6a134a031c0bb005214d453082850a32139c3f9803f13b61bcc4168063027a04ec22c82d10ace0bb43b7853f0d9614043a581a304ad018e37989db14c602ec14280290a6a20b4431803f0a32139c530885d04120b44191807905de02b40f18ac514b214042ca86c500c6058416e89270531018653180bb005214d453082850a32139c3f9884f007e276c379885910c620b40208de9043a01840aa82ed05a204ec0fa832300f2026c04a83f70c6e279c173839d01f22554265409b836603cc2ca809b0bae0d9c434885e8137018c056406180c2026c04a88a70b621b2c2c8828e8137018410e803f0b7236640248dd51cc609840ac88bf08b2201409e831b02f6297404d40ad833e06ac25c817702fe11b4080406383c6027c28082270d8a025c0b084d3042a132a030c6c901cd010642789db0de6250c03a83270f32010424e88cb11ca23a436586c9114e0982020c8830f8100de09d800d0ada26540a24029800a2162010c7ed0d7a202c01b82dc801f1bcc327400580460d644318a61000a0b6402080210de6003c427803f05b2008c1ac886314c20fe41f780630692276c53180bb197201046378331016e0fdc5ff8163100e0084640885707de384c379884f007e008c1ac8d99009236144318a61160637541b884fd1ca603dc00480811082183c4f78a79108619440378029007e01d44168328805337a43f289af0cee00a43448a971cc610c43b180ad02ea0182056c923088e0b5a031c31514ee018c23f8ad080c70d6445783290e0201d448b889111fd003e1aa835313b6167c007884f06b202b2007c00f05b2025444f8063073d003e3f98219016a025c53b867902ce240c47e82dd001e08540f8832e816b0e7c065806392aa018a056c6f3007e01d426d8328809b197400487b08043010463782d90046213c1ac8d990092361442f886110c629845818dd506e202ec2a28a8903ba394c1f583f707ea384c5ff80ad07ee0fd453182d90042167c0268a77016a21a411187ef05d628bc2238793107a03a437d84e1027a071205ac1cd093502b61a884f713b6121473180ad018e298c1fb88690fde05b405a847f01fa223c2ed837901fe245c41a88b5116626fa05ac3f507d600fc1ac88af0b4e0ca408e80e107c602d406e84ae818f1e34062839b020902b601f82370462290c51b847d0651010601189c90dce276c4dd4023909e0d6442f886110c629844d689a90046223c448888305b20ed42738041055a02b43cc87f30b4e114418a856e808311dc01f88af0b4e0e843cc82c90126258c4a2831a8047213c4d4835910c6298402088630216031c35788630216031c53082ad135a0014010802307f2030c1fb859f14b21fcc0664041808211dc49385a7122e1e6406b845b08be) (ReplayFast.packedGroup 6 0x17e442b851f04da05ec0408ab700ee0a8423b803f18de2b944ed807310be001423784170a8e248c01880330b3e01044478733062601b44a4893b0e86285c4c4400585fe11d4240845b0d32219451b832880071bcc6f4884f0b7203d400080bb1baa361442c8d991026141c6f8801d0092298427e8ccd1ca632e470980150fe6276c004802f19020e94047800306be004c56b88a680072ffc00887b513de119c002808700de26bc001835f0fe6000417f82e5090e002c18a8a770305000e1af803b0006394c07a8e131cc614ac375808b12f220144d286bf0b3e1cdc52581eb01d601a2004c001003a00240578361055100264ed80f5017600546f4884f0b7200046ea8d8510b2366440985071be2007402482ff14c213f46668e531972384c5ff827d018200441c487b513de119c002808700de26bc2958677002e1fcc00082ff1bfa2c1439385910306025c049839302ce0ab4004401792f2022c73182e5004615a400b800114c20ab400c81710122011a00bc017090e1564000840d003a11d40a3843d087e110c07240178fe60074168806505da21743b8808d09ce04f436585b108b21cdc2c8821b135100564ed8233109e08d42198231046e216400082ff003a11d400a859f018612042448a3701a2290c076852d0232102c29a838f00761504226844f068900561198231046e08d442c884f0002007400b803b002a12042448451146e150200ac0f5017632e442c8001109e007400b802f19020e94047803b046608d42198231046e37a42dc8dd51b0a366440985071be2012417f847514c213f46668e531c26012c5ff87f3002208643da88bb13de29744bc805d00de14ac09f89af0cee022c7318015111e26d200bc001004614d200ac2ff05ca121c033855911820fd449486e88027011400a4011897a16340b1400d802e004c1428477007e1dec48f88970e8a01f2005c3f905ca0162004c0910f0205bc0df81c1150d0016088818e800302ec4318e53000a3204000800d17fe12f404c800b09fa333465c87b513de102453085b9001221640028c81001a05246ea800109fa2ffc25e8ccd19721ed46378857009a02644f78d990c2600b401f85b914c2213c6c288130a0e010c01a801107ba16cc0148149109e00146408001001a2ffc25e809909fa333465c87b513de31bc42b804d14c2298c6ea8d990c26361440985b90a0e010c0168285007e146427384e309ca006c0028c81000200345ff84bd0132002c27e8ccd19721ed44f78409009a0f7c5308d990c2623746c28813031e394c201852b14c611fc1858a9319ee0a54012401b8652006c1ad835d01c900460008a63000a00345ff84bd199a32e43da8e530a5632040a48c6f10ae213c53084fd009a02644f78d990c26361440985070086002c20483df11ba063c201801f006a00b4142803f1c2626bc0ed81f71cc60974074851704c602a454d810f0406017c4bc80750b85002634d8dd518de215c02683df10b2366446e86130012213c6c288130a0e063c0218403005a298c42f800d0c2e0c2c3f9869b050a00fc000852b1ca600140138011010203a44b08e13135e076c11d805b015204944a280d5059a080c2cf803312f203bc2e1400994c600046ea84fd000a00345ff84bd199a32e43da8c810d3631bc42b804d013227bc6cc861311ba002c20483df0a56394c4ed8a61005a33dc0048027067a384c3848083031e010c03789af003e08ec1e0805b0df20ccc09c8876803f298467b8009004e007a01ac005190200040068bff097a026400584fd199a32e43da89ef081201341ef8a611b32184c46e8d851026063c72984030a56298c1858cf7004e002400f4029800a3204000800d17fe12f404c800b09fa333465c87b513de10240a48c6f10ae01341ef8a6114c637546cc861311ba213c6c28813031e394c2dc85070086100c016803f0a561c141af8329061633dc012c027003f384c4d780bf03b50036000829f001a00b404a80530a6e185c014400d90b200045318095053e00b4029853705b218dc04483f7010209f405982710df2213c545847f007e218c065875a800b298c0648005004e384c000829d005a09f467b8cb913b629847298149109e31bc6c280df0fe21edc00f80b910b2186c28b8bff10c636640628163009229e4031881300f2063c037800d08fe20b442f85e5048e1ca43268087003202944d784330afa07dc57c8e630eee29a2006c0250059001642c800114c200b43298863001a04f401b8617005a006400287470386282a002c00505a1006e29a822b0ace027404f819e8003000453140078de61fb439b4001800e00040a989b4800300b400d80b900021a6c0b6803f000e276c182882d12360c6c0db851110c20c3a00dc0010d3605b4016803f000e21644ed886310be26d4123847f12360c6c0db801b102a145c012c03f02da246c0dc81bb03b20474074801f00fe249406e8241086601ec0124001800e026c0004007909e0144016885905d200e434d8e530b72001c53080bb197231bc19880b7004e384c0048de91b323614024804f005a01246c28e530b7232e46378331016e009c709827d14c200d4433801f019e05b45ff805502c6201c1108a790c8601bc11d89af0fca3754421404f9902000412286f909f611144038bff017a088442b8a79009e204c088818f010e))) (q (q (ReplayFast.packedGroup 3 0x28c01e82d100d5001600e800102060014235817f08da111c1a24005803a0004001884f0de6185c004800b13b61bc40b0802b0b4a003c2cf86c9000e1fb43fb803f08ee0a140d180a30eaa1d3c0f380110912117c002401185fe03d406182ed00ae24ac3ef8a250945002e000801d007e11dc37989db050a000c36487ed091605c457481a3063606e405088590b22030c1768739135215b2004c4770d921da403882b88007182c0008a61003a000c15680190b0203c409d82d110b2008a001c001003a000c05783610551000e05d8cb91902213c00186f300020bfc53084fd199a00745ff87f304fa00443da8063009a) (ReplayFast.packedGroup 2 0x2312001c003000209b2001c003000a00243f68a610c2e1b244e4800b13b6001c42f80850e160b6a005c4f50db61b243f689db10be02142b68991004100260008005055a2982002ca6100020bfc00e8103007e11dc4ed828500061b240058007000a02bc1fb80b10622151c22382df05aa0024000817a8013)) (q (ReplayFast.packedGroup 1 0x147c00e817b01b2228c00180010a3e05ec2e3801d064202f42238205038e03644ed80050dbe0032002c0030002147c0bd801d064202f4223813904fa) (ReplayFast.packedGroup 0 0xa6314c203d444980030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40408a40800080000008000a0000000004000100090a00008a4200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40408a40800080000008000a0000000004000100090a00008a4200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40408a40800080000008000a0000000004000100090a00008a4200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 55, 59, 77, 79, 84, 87, 100, 118, 157, 159, 175, 203, 219, 226, 229, 231, 235, 242, 250] 0x40408a40800080000008000a0000000004000100090a00008a4200000000000 hsat ?_ (by rfl)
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
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 59 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j20.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j21.mp hpred)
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
