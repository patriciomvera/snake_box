import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10b139) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c6384f)) (.fork (leaf 0x10a16f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de39c678af)) (.fork (leaf 0x15229c52889) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10d1bf)) (.fork (leaf 0xe21a433829) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021e434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x153876)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d439855) (leaf 0x123896))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a804))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1c22844f821) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c6985b)) (.fork (leaf 0x20220438841) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1706d929e)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ca19431845) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61ec39863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b4558a3) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c638a7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc4782f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2b452825) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x10915f) (leaf 0x6604c)) (.fork (leaf 0x17e2e45b837) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e86c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1c61cc33863) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc31833) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d22c454889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x128820))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15587a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee1bc34867) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c175) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x13224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee62a2)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219422825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea39471865)) (.fork (leaf 0x1a626c49883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1111c5)) (.fork (leaf 0xe21b435865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3d85f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1e62d459893) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b7)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10a177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10f18d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca29a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31843) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622a452889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21e434867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2644b893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1da2f45688d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19231c62889)) (.fork (leaf 0x1da1c43684d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1662ac51883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f636c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1736df2a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1b434865) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a625449883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c6584b)) (.fork (leaf 0xde1ac3384f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x79072)) (.fork (leaf 0x1ee2e45b837) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16ced229c)) (leaf 0x1722dc54839)) (.fork (leaf 0xd219431845) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234467891)) (.fork (leaf 0xf61dc39853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e27c4d897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x185703604)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d234464889)) (.fork (leaf 0x10716d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x152874)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1b432825) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043f879) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2bf)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c32849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021e43b839) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2bc53827) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846c8d1)) (.fork (leaf 0x15e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12620c09803)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe619431823) (leaf 0x19222424809))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437851) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722a453889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2023045f8bd)) (.fork (leaf 0xf21a433849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17def42a6)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x111195) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d439865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43284d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16629c51883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f636c6585b)) (.fork (leaf 0x12622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1508f0)) (leaf 0x1722d454839)) (.fork (leaf 0xda1a432845) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x13625449883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10e1d1)) (.fork (leaf 0xe618c29833) (leaf 0x121892))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1762b45588b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x105147) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3585b) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762d4598a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ce31c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15626c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x72064)) (.fork (leaf 0x1722dc53837) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16bed029c)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224446889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0x120810))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239464869)) (.fork (leaf 0x17e2844f81f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622b454831) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x184f022aa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e72a2)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xea1b432825) (leaf 0x20230440841))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2644a893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x102151) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c22844f899) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2bb)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a433865) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de344678c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023846e8d1)) (.fork (leaf 0x11318d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb29a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc758723e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1d22a452889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21a433829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc56831) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1816fb2a8)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1aa34c62895)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x124818))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xea1a432825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239471865)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0x12689c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3545a875)) (.fork (leaf 0x1de2bc5388f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x610a212422843084)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16f6d729e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1d432863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63d479873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1568fc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc3584f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11e23445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x5a034)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a6ed2a4)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432845) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d439855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c48821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43a859) (leaf 0x12781e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6584f)) (.fork (leaf 0x10116f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431843) (leaf 0x15222414809))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c437869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622a453889) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1101bf)) (.fork (leaf 0x1d21c434867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1538f6)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x10613d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10e195) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2c45688d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x20220430841) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722d4598a5) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x150870)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xea1b434865) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12e25449883) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61ec39853) (leaf 0x121812))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17e27c4781f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e2d459833) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15787e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xde19c23827) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c53867)) (.fork (leaf 0x10d197) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d452825) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6789f)) (.fork (leaf 0x13623c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x6a054)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e8ec)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac31843) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc29833) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22e454889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x112a23)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1558fa)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xde1a433847) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x10f1dd)) (.fork (leaf 0x15224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x85)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x176ee65ca)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122894))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e324638c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1822844f899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12a824))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762dc598a3) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2b9)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10c177) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846e8d9)) (.fork (leaf 0x11218d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca592)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1d439833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722a452889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21a433849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x10d19b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e2644b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d432855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x108153) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c62cc51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee02a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0xea1a432845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d2394718a5)) (.fork (leaf 0x13625c49883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762bc558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762d459833) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x105177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be35c6785f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2dc59897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f8ee)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1b432863) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d639c71863)) (.fork (leaf 0x16228448889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15e2b45588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x15687c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c23827) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc39837) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1622bc5382f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc35867) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x4f01e)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1528f4)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xea19422825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a25449815) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1e638c59873)) (.fork (leaf 0x1622b45288d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844f891) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x2022043f871) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc59893) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x63e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x202384688a1)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2dc53837) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(finish h)⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1686c929a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4788b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c436869) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x114a27)) (.fork (leaf 0x1d22a453889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x114195) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d432855) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21b42682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c629c51883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2d459895) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x172ede2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16625449883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63b47586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762d459893) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x73066)) (.fork (leaf 0x1722dc4b837) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61cc35863) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439833) (leaf 0x120890))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822c456891) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xee1a433847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21dc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b234464889)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x87)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1776e75cc)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ca1d436865) (leaf 0xba15426845))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2644a893) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14227c4c821) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bd)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43b859) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846e8a1)) (.fork (leaf 0x13e2444788b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11620c05803)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb594)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619c31823) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d639471863)) (.fork (leaf 0x14224447889) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722c454889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21a432829) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c457891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1a433863) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea35469855)) (.fork (leaf 0x102175) (leaf 0x124898))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0x11b806))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1518f2)) (leaf 0x10e1b9)) (.fork (leaf 0x1ca1d434865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x16626c49883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc5588b) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f63cc758db)) (.fork (leaf 0x16a2cc51833) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2b5)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x108177) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2dc59837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16fed829e)) (leaf 0x1822e45a899)) (.fork (leaf 0xca18c22825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61b435863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e25c4781f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16e2d459893) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10615f) (leaf 0x5b036)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17aeee2a4)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1ca1d432825) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439865) (leaf 0x123816))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2c45688d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1822844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043c861) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec59893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21a433849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43a839) (leaf 0x12789e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6388f)) (.fork (leaf 0x108a0f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1101a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x492019c03317b109de70b8e2c84eb2634635898681df03bc5ed4273931a31b44c54271a04604e4812426f98560892078cbdb04a203c210bc0d7042d09b6127822e84d73fd47fb8a85150e049212cc8c516fa0962134c0f117b503ae5ed8c1501d5099e1d18c4b073d099638e8ace812b025432e8bda84c33d3c7b141379f7604dc7de425da08a097212fc4ff054d04ee09d904e84bb04ec826424d849a2f8a103c7170de6081a12dc86d10fa08ba11ecb7d04790966116898284af22e44c5424d86de30ec1b8424b8e3221743c3877e84932b3c65942438f0e1e2c5fa42419fea11f47fb423fa072152c81d423d918a260a09dd0490276412a11bc6f714cd08b64a2822c8463276c4c5422f8376088a116c943024108ae3bb8c7f0ef108865b78b7917e9087e45f8904843b112461d844a8437262c6528984842f047409241f19cc607c4732411982322f8a10ac13b0b09084e09d83830b09020e041863f17c5083e5f28445089a018c23c8122841b260c08b8988840f04ac3d686d30d9908160a5846684071e443cb81e48403262c64a898883ff2df4495898283fb215442b8bf483e7329c5a041ef943a287c09041e5932607920f6c3bb074207ae1a18345023d046608c896f03cb265c09241e381ea03dc09141dd925224b409041db83d230840f2411997c625ac08c896e83b305d40e9c33b066e047a0e6c31f064a048a0e5d06b20f5059e0b38ec48393059c76141c782ce3b020e2c1671d7d07060b38ebc827f04fc6ee41bf827e376a0dac13f1bb106ce09f8dd6836304fc6ea415182a2373a0d7c1511b9906b60a88dca835305446e441a582a2371a0aac1551b61068e0aa8dae834305546d6419f82aa36aa0cec1551b5105860b08d56832f05846aa419382c2354a0c7c1611aa1054e0a98d3882b30564694418d82b2349a0adc15b1a35053e0ad8d18828b342c0a2814f19f906260a28cf8830f2f54150413397a204ca0c2c29117c9060e5f38b7d02fb2314533417587660e820b8c6ed0efd05b63c286d90ea505a60758bda82cf3ae40008eba82c736cc3708db482bb2884511812082af1d54176804117b1009e5f082ef004e0bda0aacda50256369a0a8cdc31b8a053637d814d17cd051e6d98c1d1b6905066ef871f1bc104fe6e881311ba5002e6ad800b02be05846c6813f1a92355c6b3800b1b1e35b46bb413f9afe35f469f8c171a81002e0b1816702c235640af8d4b02ba34f40ac8d2f02ae05040a3815102aa04fc005907920ee32fa005c00b199904fe09f8cda82ab0554672415182a233ca0a3c1471a0505060a08d1282af055c69041679ab635aa0b1cd6d1af505160a28ce7024e33a20a2c14519d505866a6812d1a9d057e0a9815d1a75054e0af816102a6053c0a28d0d1a1e341c67d8cfd19ee33ac0568ce882c3056c68e415f82b234aa0aec15d02b6055c68f415d82b234b20adcd150006345a0accd23025234920abc14102a634420a0c147028234020a3c151028e33c20a8c15502a2338a0aac15502ae41dc83a8cbc82af002c6654155827e33620a9c141029e33fa0a0c147028233ba0a3c151028e33820a8c15102a641d48398cba82a7002c6644151827e335a0a7c141028a33b20a0c1470282337a0a3c147029e41cc8388cb8829f002c6634147827e33520a2c14119ba05140a3906f20da32d20a3c00b1985051609f8cd0828305040a2907120de32da0a2c00b19890506669813f97aa333a005cbd1198100260048c61001504f60048c5f001504ee0048c5d001504e60048c5b001504de0048c510015001e0048c35001500160028c05000d04c60028c03000d04b60028c01000d000e0028bff000d00060008bfd000504ae0008bfb000504a60008bf90005049e0008bf7000504965eb8bd317e1048e5ea8bd117dd04865e98bd717d9047e5e88bd517d5047646d80068237235c003411991a6001a08bc8cd000d0456465800682271c4400341118e1e001a07fc707000d03ce381800681cb1b1400140e18cea001a06ec673000d036e337800681b319b400340d78cd6001a06ac669000d034e333800681a3199400340c38c46000a05ec61f000d02ee30d80068173186400340b78c2e001a05ac615000d02ce30980068163183c00340af8c1a001a056c5dd000502ae00385db000902a600385d90009029e00385d70009029600385d50009028e00385d30009028600385d10009027e00185cf0001027600185cd0001026e00185cb0001026600185c70001025e00185c50001023600485bf0015022e00485bd0015022600485b90015021e2d68008810b15fc004407f8a0a002203cc3e9001101d615c800480e70adc002407185620012037c2af000901b6155800480d709e4000406984e60002033c26f00010196134800880c7056400240618242000202fc11f0001017608b800080b702e40024059816a001202bc0b300090156058800480a702bc0024047815a001201dc0ab000900e60548004806b029c002402f80e60002016c06f000100ae035800080530194002402780c20012012c05d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3e321f3cf771f190f967a78f6487c73c9c79e43e19e523cf21edcf291e7d0f660e28f1282cf3a240b343d59d16059a1e7ce611ce90efe7308e76837f38d4724400b801638920d7c00b1c4505160d781451ac106be6ae8d7282c341440b041a3a0a2415a0acc1591c1906360ac8e0a801705640058e0e82b706346fa4159877e068c0df81af02b605646df43bf831a37e21dec18d1bed058682a81608277411c09d423fa06e08fa1dad035047d0c3e819830e875340c41874271a01e09c21ced00d04e10b9680582e485bf402417242dba00e0b6a16acfad05a907267d581c8826f3ea409b82df1f6904de09b8fc087373c6417fc2d91e09071676a81c4836b3b4c0da41b39da206ca170cecd03590b660e082ff05c23b2c16c8eda85c30b8477442ff9de63bda0b3ce9b02cd06a674c81a8833f3a5c0cf42e39d26063a0e0c39903820b8c74882ff1d410b8e1718eae873339ec1cbce67072b39441c9ce3b072338ac1c7ce15036338040d2c1411bdd06766cb818882830b740a081b1034a36dc6ca819c828305046f142dd9b02072e6ae8d6e829f33dc0a7419799ea053a0b0c1cb02c2065c830416182c241a20e5c1cb05ba065c82f42dd82c2419a138c27120420b7480c427184e240aa172c2e5203e0b7480b42e584e240a216dc2db203a0b7480a42db84e2409a16ac2d505be3ee216ac1371f8907260e482df1f6d072609b8fc2838f071c16f8fb2838f04dc7df41c5838a071c16c8ee2838f0b8477841c59de63bfa0dac1b5038a0b6477041c585c23bba0dacef31df906ce0d981b505b23b7a0dac2e11dd906ce7798efa835b06b40d982d91db906ce1708eea835b3bcc77c416782ce06b417f8ea8835b0b8c75b41a9839206a417f8ea683530b8c75a419f838e067c17f8ea4833f0b8c759418f838a063c17f8ea2831f0b8c758418d831a06d40ad8dbb035906360a08de6831306240d981a9033e36e20c4c1411bc9053e0c782d505b606340a7818905c90e367d283bd1f450b463c282d08717276c4f583a6840b2df45f38b8304090e2656c8ace844b08946128228827b2f743eb8c690fa903be1dc813d097a162c2d740eb81d603ba10ec21d17c9081e50f8206870f119c5f343838fa62f721bdc7d117b90de63eb8bdc800f001c44a436b86d62f8a000c00111450dd65388be686e704f42d740c981922f621b8c12d0cf10dbe4b68be284f7000413d436d800618821b4c36917c50d961b98be286c304c438a435f825201da066c0cd17b103160628bd8818f031c5ec40cb81962f62177c2ef17c100c6093803085db0bb45f042bb800a0aea1aec44d17c90d4e2218be486a311245f2434f888e2f921a6c44b17c90d062348be6867f11c45f3432f88de2f9a194c46d17cd04e609c8508825704ac36642f785ee2f8217ac2f517c10bc61788be0864f1f3c5ee40e981d22f6a18ec1290c6506863528bda83271a9c5ed4009801216da020c04117c1056e0d081931b3636746c98d911ada2f6407e8d7d1b0635c46ad815a8327064c6b68d711ab6056a18bcf7b04f23df20ffc8c503fd0c56708878d1c2503b60768bda82e31e140b840f38ef603cc3c48124862300a409142e585ca342211fc23f207d0c3e11f903c8327064c6c442db85b634d216ac2d51a850c365ee863d17ba203c3e9430b9cc6204c73243099ef626647be407197c20bbc03882f0860f001409142ff9d3e095474e42fd9ce239cc7318e651cae30c472742f397c20bdc60482f285d70a341b542e983ce077c237803b053d0b9e5f28b5916ba2f8c146844482bf26544c88bf482ab1c8c394812082a70dfc4cc8be282a311ac5f34147824e17aa09fc7330e5a0482037cbe708de119c03788c7030d002e0a382e7027e05440ac8dc102aa002c6ad81531ac635b46ba400b9ada057c6bb8d8b0016368a173c1411bd5051e6fe8dfb05ce051c6f642e782b236f40d781bf034705046f4415983460b9c0c98d8b02b2057c6bc42e79b42064c6c38d7d1afe367c6c98c191b21064e0ac8d6d1ae9056e0a28d5e82b305140a98d64828b064c17382e902b2056c172814485d30b6c69b42e785aa3512172cd050c16341a171ceab000e3ab2170cee5000a3b9a16fc2df17b63ebc1ec8fb085bf3ebc4f78fb085bb2f948088293202508fe5f2823e832f416c09e905c82c3418c004906482bf054c6b4816105aa057c6a44153832e0b7416d815285bb0b546a342db9a622f74699808317b10b6676b88c71db10b5e5f283f1041d0b5669f80951a810b4e092812d02450b46376877c859f241448785ff05960494166c91517e90b2e48982c485932b6456742c78faa2f72162c91902490b0e15682bc8583053404a87f903bd0afe1978be0857b238c1d042b98ef603cc05e8124856f2f6c06b80e10d4d0ad64b48be285671f345ee40f38eee03cc3bd42b186620cac09142af9cc639944158bdc855b0eec5f0407387a60e8a031cbe105ee009c5f2844d088a01cc03142ab83c600f4063406380c6048a154c5a307450a9e0db817f0b46094411142a191c2239c090429f88f211ec09140d397b61aa406986a4842f263410b8982853b2b845f2828d05dd0a6e4d589af02490a4e2688be0852311c460f846a851f14ac28e81de84ff398c0fd8e64847f40e481d823f16b62f8a13ec77f18c61df213cc9a5133e) (ReplayFast.packedGroup 6 0xf4c1d542e185c20fba27ccf031e1513c627884f917e50e161c2830917c513fe5ed80ed181e09a227ecf8509f713047cb813688df1e2423743859ef60e147be426b848209ac5f344f99e560afc79644f19e5a3cac1968be087333cac6248f2c838f0e640e344ef93c610be304890887bb276c217416f87ba2f720b5cbe708f6050c088410982d605bc08f41038842040c084829e84ff395c736419d97b235b40ce41f184fe07c45f944ed8f0a1bac3bf44e583020034271c03709c5030601b82ee817f02fc060807103c5138e018811e89bf398c2568e6487830f045f944dd897e3f7226cc1490221135e04a89828097012c075408381062f6226acbe117ca0a3403144d391860002268cbd9007a0f1406544cd878a0fb2264cf171e6e3c0c1c84489876e0cf41d0440f8cfa103a029c0c500a6031a236c86508d90fb65f0828d09720bba07dc0f901f62fca0cec145033a03f46be43bd83a610a21c6c131024908fe80d823e85c30e341f641c789120e340e342dba0360b6a09bc38d026d058e0b183bc85bb10cc17041b3886606ca0a7c163029e0b7474141b5886606d21ecc43307b106360b1818c82b7058c0ad415982c605620c7c1630866053c0c742d382c6053c16941ad829e058c21981ad1e8d0cae0b1814f0655131e0a7816305ba39f20d2c163029e06920a0c163029e05020cec163029e06720a2c163029e05120d8c163029e06c472c41bf801606fa201d01b080509c680d827085cb406c17242dfa0360b7a1fcc48907f10fbe24483ee83930e340e442d5871a3e8416a44c189123f3225fc4891f9d098e2b184e707ae098c2ca8008897b12841498248897705cc0bb811e896b2f9c0a581e6896705fc0c0811e89630bf471b8e40895b20a4412812489533cac1528f2c894f2f641dd80370189128e5f0803705e1127e3048904892f2f84192803d05e9020e0418bdc892316a45d88224849b2f8c1db824c891f168c0ba448d84a208a2245c14f02c6050418a8276890b0c841918bf2835f27ac4ed82668017058c0d7848b1bfe06ac242800a8917063400541ab835637b2244cfc7144a3f220b1c16317b9053e0a78bd8871b0e345f0448582b605621aac35b06aa031207ecd9301fa36421b3c04d13c62f6a1b1c67d0d020482064c36306ce03220aac12102aa1b4c05b4483970210ea022c033008a00c223fc29317c90a16142847e886f1824482413f824204fc372843688ff0a6413d407580ea0e14091447d8a7614e2239c7850dd61dfa238c55d0a71065e049807681bb034406a8196816b093c05a40d581aa03740c9446f8f0a049206bc9830862263406b812488db1e1c3bd40d99702196c4c140d181b203440c9446b9fd63fe21bdc4cb06f511a6210854704290e0e5ee880f0c7a065a1bdc54906e5065e5ee837b18e60e0a0a2cd6d0289053e0cb8041029d119e7858f1e88cb38443ca8e12835738440d58e1288c3079413a8201117a1944092445b8cae048221bc15d086d08ee222855d087504465f38151187a0cba085cbdd0476042c36c81110ea5115e4cb86511311114e7ec8fea884b10943a844519c72390214dcf7b05363df2226c1b70372047a225c9091922242a224c5ff1211111e5ee880d021511165be856517cd108623b84208887263406b89828883398c4128e64887f08e41198bf2887b1b3c095443b99662d0221cc60917b5042e5ee823b0db20b1a082cd931b2204140858122886f0484368812a886b3dcc7c444339d8e061476440b582f2088a057c0b5015e064a218c8b9131a046c487442d885a07944c4422f84a208ba217c8b9121d10b66368653082510a61db83a0816f1d3405b8752884f2b6456f8bf4884b31cc3a7415382a6048a210c47517e5107e4078124883b05341c3441b84a22f6a20cce411cad105e20a8c910c02242a20ac601121106865ed89e90341104e0f28125117226320d0cbdb0cb618240d044118446308c114440f8cae0c72206c233048a08a21eecb6d07ba2f8a06dc32701b60b1a205c91f12362fd2162c2c5104a20a420542c5904220a44158825058a2fd2205c91d0249043e02c805501950436087810d17e510263c5877a8573241448481150571101e1fb83f5023d0bc61788c3905e90a06140827a880b0a1413d42eb97c60f745f28be303a60ecc175429185222f9a1eec54b17c90ed633d831c830b06145f040cd97b2033460980c6873b0204064439b9fae3fa20e3cfcb1f4e071a1cccf811f250e5e7ab8f70872b3d5c7b543939e623d1a1c8cf071e350b8e7838f2085c30b8c170438f9cd239f219ace691d050cc671e8e5285ff38f472c41a5834a38b216ccdf11c1107066f88e02835b063c1cd8f32831f063c17f8f1c831f0b640c781ad03823b3a16cc2d91e11063e195818f07323a52195c2dd072e39fa16ec2d3072a39aa169c1b1072639520d8c1b1072238fa0d8c1a5071e38ba0d2c141036238620a0c141034a38120a0c19d028237ca155c01d00360aac5ec412993d60f7203bc12900fa06e403b42a58662245c490832b05a5072e2b682a4831316ac19a41358b5604d20a2c1451b06062416e8d98833b05140ce81cb1b0908fe1ce823e84e309c41da4403873a0ed2200cff120050ffe7f9900087fb3fc480043f99fa23f8a1f7cfd11fc10fb67cf82d487d73ddc7c743e99ef2))) (q (q (ReplayFast.packedGroup 6 0x16562608f22817b02f43be457d8c022484225416197ce2df42be413b8276058228ccd930a3236421b8c63d0ca60dc22c2c1450381160e79c85408b033d9c1ca453587660e82062c03f07760312086cd93021a3642272c5bd0b0e14d41c884df0acd0f664cb898a87ab17f43bd400f8022003c27241b587aa06d20b3c1670369068e0b383d8827704ec0d143e58b020f922acc5811ec115062c08f5e831b06342c2415982b216120d4ce870351131e70e8582827f147c09f44958f521652060c0c117c1124e04b8558879f15742a0409f849e0f3a04ec09d013d0d9e4f5836704cd0a161fa8284830f231c0c341338a5e04ca0f1c493092a078a025cbdb01ee012a002cd931b22001408242dd86720edc1d04201898e0b720f3c15f040100ee0ef803b03cd16ee73683348a6716ec299419f9ece3dba0a7c14f033d15fe462857e8b1f0edc0e983a0855f398c73282af0b1d09de13b82fe8b93147c29c45c7854223140d645879e6e161a2ddc38f1cd910de4f1843688fb364c6c885bb02090e3e1858e4e860f0e3c16e4005800a1462162ce63058a39920face631cca07d423e41f99cc6399426f81f903ea0c1a2e2c1c51fd91326795891b1e590e3e16d838e87533cac796853507510e662c383990991170e1498248820f041c08145c19d0a06a22dfce1b0b0516f679a85868b7704c428c42bb863e0aea2dcc2771c850c3e436850c85b709dc198425d85b60c3c12e439387220d941c945b79e1a3c7a2dacf350b0e3d6a2d9ce81033d16c613b8e431cad0cae19582dc8933126424d81228b5f219c23945ad924210522d5c91707b904f636c813c8b4b00dc01845a182420ed632b83b48b3b0e441c9459b97c20eec177457f854215fa2cbce6303f239922cac1bd04a2088a2c9c251044514a6795840b1e590d464f4852881e705c409285fd01e50c9e1ae835102de0c9a2c8c8bb122e241a2c7c82117e9162e3c286d90ea915ce1e683af074515c630381468aab249c216447d83f2048a00fc01f0719010e2aa847c806700cc021456f92163194487439f93b60e7a1d4c9170249091e123822685170ea412e407f80fe0a2c5f98079074514ee29d853f17e5122e2b78d5b09150e4e2b88392829f356c2b7814e87cb15c41f242618ae20982169cd5b0ade0b4a195cd5b0ade0caa263cd5b0ade131a0d2cd5b0ade06920a0cd5b028105166ad814484ef15bc13b41b18ade356c0d841bf8ade06fa005c56f001638d4725413b8ae604ea12ec57304b9161e2b88f4a8b0b15bc71945838ade38c22c0c5711e9915fe4f48605120915f646283748087010c018441f901a107a193c52f064d06b64f48436831f15bc2b88d5b031e0e4c2ba81ac8af7182406982b88af318243bd4335866a067a2bbc0d30a7915d61cc8f168ae715cc5f39041171a410a2b9d0410aca410a2b8cf410ae23d044978f428ae32f8c19e8f4285fb397417e456f9c4e06f471444b19c9e396c258456d87760e822acc0990c0e15622b5c4dd1fd915a646f88e5024103061e280c085f30f1417c4567871e0b7217bc28d05ed0be601e82f886a70a341a945619cc607d4732441184a2104208ec117023a0dd22afcd931b221b0435f8bf48ab70f4c1d145598542112a0cecd5b033914ce7218e570a65154e30489e912210ee625a8f22856b2f8c15a8c9f06dd0ec61e583b107450a2e1d783b8841f2f94091828b041d154679582b11e5910ce0cf8e6d1d010d96795838d1e59015e1b5805706c9067e219819e85bb10cc16e41a9886606a21eac43307a9059e2198166831f10cc0c741ad886606b22a7cbe5080e0a7c10e454d897212ba15ecbe106720ecc15e454b849e088a2a2c04d006115062b0817c8a7b278c15c453996b224ac5a044519ce20bf418584508a0718042814537895a2f72220c44117b914d679589211e5914ce7378e37066106860d0887317b5130e2618be08a63180449089068a5f1b845ee452d97ba18e43d883268a53115c20945278c021e243bd45258f0a1d42290c017002207aa27fc09109fd147e3d687b102410d8636c880d0f0a0d821e0c3c9078104ae37a812a85270a4c5f244339d1e111474641598866056428d8e0682b3056470f451b9c22384c6148dfe8a331adc35e8124852b0a5413d4517930632744c24515938a0e821cfc9eb073d12fe5f083b3051a009a21ccf731fda3e2428784dc87f308d413743cf84aa094421c877a84df09bc11343b987722fca1dfc3cf077e398c7328e5b1c9e30c21f7c1bb09190ba61748be685ab0b541fc41b385aa0fba0cfc19f036506360c68e1e8867056471043f9897e0fe20e2c4bf1fbd04de09b8f811f3106d60da8433038a3c52260c1b51e2112d60da8f0e826f04dc26041c99f3a0722222c85917b9027e04f8a2105420614000410b846a042a175cb5905d5103e4938639081d0a1619b828482fb05f45f343c397022df422284b4876b1e9c31c83b4871b245c158892107190dee1e1837a85e30bc45f04513837a1c7c41e822285b3058c16c439d873a2f62076cbdb012203b21d2c9eb13b60e92288c4cb098a2fca287cf9b0391143630487768417082c1d0450b80a200c2284cbd9006e032a283c92b16b2120e3d084828a0b24ac5c08988830728540c145038f121df205dc25103b502c605d80b10f0111c60dd84708a03) (ReplayFast.packedGroup 6 0x2465ed809101ea09a21edcbdd1c6e1e8472083da8463079411845d58da60de22d7ce57057d0ece38c85ae80af2f845f28be30a860ecc02b42e39e1a0b8a11bcb7f046d15962b28be0818b03145ec4295823e074c14a45518aa22f822e7c5d109160f922dfcbe10246073427dc3bb09f516ce14680c08aeb161416d451b862a0b6a263c5830a82122e2ba8f1e80972f6c1e9804a86bf078408f431f97c20c7c1af432d84aa21b4111419d833a16fc263851b03810afe71b8bdd0866122c1858e4f05b5019619682bf00c9161e25688211056244c5fa4025807a0094176457793b6035a27dc03d05e1021627d80851f0906ae16d81ab05b113a65f384e900a90f6632883d886cf0d9c258451793d2145a1a7c50303c90d361a68c39069d09fe7818be10b0615042548f1f062a158478585b904fd135e471890486632f6c3418576828b05142df84c70a3616120dfc4d70c29068e0df81a282cf0cc41b383bf0962059a2acc5f317cd150679d854089833cec2ac43e59e760f9225acf390ab112662608f2483ab12d40ea41a99cde06a2245ce6f0b6506360c68e4680170634005415982b239121b3c1591c8d0cc60ac800a85ff122c17f42d989160cc20d2c48b1c8506760ce82d8828b051416c414f834a053a028c05106cd0b9e1738be4873b285c24c4329873a2f620c5c0ab031504ae49e832881331ee409540978132025a29bc0a30a6d15de2bb8bda83470efc0d145459e06058a0b3c5c102cd068e309816682c7068c0ac819d02c5068e0058e371c8a0efc0d18e791761148e01b81770a89135e0a28162819f0204067435f85120bca097c4cf025d016e462805a818b08d406242d385a60d7a269cf171e3e03aa24cc8e109a5110614f849902c10e9e1dd83a281af02cc06b405797ca2f845f1828d0672015a0b4c16913d6135a1afc5cf0bc5023e1d38523074501ee03d808f067606e41af40098ac60022207c51f081d10465ed825109fd0e665ed8d7f082205146f685d48403159c10084410bf102ce059890481d70e642de4025804a00a40754175802600340e98174872316f42c38575072118665f3814308f6054230bc52718f2140a114c445109e08a22d3c13b0b4d14de055853688bf117c0ef409386de2e04049455b8776156a21bc8e3086d184647186108c2b37fc18a860e8c2711442e04113822603fc3be45538976152a118c09504610f8626d84e717e5072e0e5812887b7393c72b41d587b60f842ba8f2283a307440ea80e8864f23142a941c1833a07020eec32705420772308c437022a13ba307ce070b7d18361dd83a083c70494490811a818f01f41af4071818e01c40f1421f848a094c5f94027804e2f820eec9e9043e0772301ce5b1ce10d863758360816702cc48745ff8cb6277c10645fb829a00ea2b2c31f0ac9053e71b814e8bf3158400245f7969e2dbc21d45778c1215da2facbe30a8e0e041b445f382960ba2121c2430efd17c647681468b2f050c197458186e6159a2bfcf1f083716f420d8f2c86e7165c1b94565850e0bd223acbe709b611d402a450b91be17a2212cbe707e2129402a437389be000c2b0812286e317f43c4877a865324ac2448be28623107c0f283710249078601b8328834f12e40d340599e060ee201cc03900b20782139cbdb0c1227a4439865b0325078e029831105e103ee0f180fa84cb08e41b941a785260992043c71d08de1092042c317000604a2032c065010a021c5f9418b83ca22e44938272825f069c097818a89cb0104178441b8b7a139448b8f2a87bf13ec2c08f8686cf182c1b38904876b139c210436f8aca2e345f3435397c6028405381e512560dba1a4c0a9014e03f428c8bda867f182c304841b01d106360c68e1102b2056c6f68c271c2506c65f1892f0691053e0a78bdc834b06940d843298022142a095c0990255054e4ed8152812f025c2bf40c5818a2f62193c92d076904a60948f7a832b05340ca877c85cf05bc5ac82e717c6314c1a940278972009a058c0b10249072e098831680b72df44c6405597ce0cfc6108328806b015401a81e0808f016c02381e082a727ac1d341299efa0e140a941078252072c1ef4103853e0c9a080c103020e040414f45ef884208721cec0f507390dae5f183b700fa0daa253c251089a088a17bc4a7023d046e5f084b905ed045e08b811b120d13665f3855d09b117b61848f5283df2f9c0f781228bd72f6401e80f7018d09ce4ed827289af135c13445e993b6087a2f3cf8709f517961c6890e80c7182c482405780ae018a299cbd9078a014a285c4bb0a15114672084b11cba11420d8c19d02c6381c2df8e43036214cc5ee414f85a6053a2f1ce4f0401172e4ef85ca8bc306f42a544cd899a2f822efc44d0a950a5e5f38407052107be14f8297067d04ae0f7812a842b011c10a40938126077a14cc2990409177613083e68bb70c8c17945a1877607ac280446b97ce3f9c120846a83bb07742d045d987a20e8a2ebce4104ff09fc2d945d585b20c542df44ff97b603d427f443d8dd210f2076cbdb01ea03b21c5c3bb0715174e73681a88ba33ce41f245cf8ace0c2c5ee45cd87760e822e5c65b131114d60e98534817b105430080bc893f057c1c7c9891922261a19ac8c513d2127a0a7c335071e053a069c60901a507267c281c88aef2f6c43689e30aed)) (q (ReplayFast.packedGroup 6 0x3d9c73c8047002201a4102829709ea11dc23c84f10842041403f83e30ae60d341308d7d03ea0f9c0a28d6d0c063f540a081a50b820b8413f83fe808f0eec1d183a117ce052c0e181b1023e0d2c29184a304be01e4023859f00dd01b60e1809b09ee0a6201ccbe1076e2ec400181c3003e141c2d4826f046608e45ac8be71256178411d8049175e052c127801706be183408f83a306b6011429184a3008e0a7c01c8508803f007c5f040658466091a024c1b70a95007e00f8bae806b168c275401f9762000c1278be702962f8c00d83b70b52152c13785e1002e06dc11c8233041611341d1835f067a011429189eb17b6012403a8be300362ec400185a90a9609bc105833d089a01141d189eb0092093c5f38233047206dc0a5816f162a030425184c500f2007c210829f0ac600d200fc1e100ca231c0368443030e0a8c09a81890266007c1994075847603042518047053e108c01a404780f22f9c0a58065065e01b40c384f5020d00d601a804680cb2f9c0a582910a92158c2ab807e8093070c5c081d70906036432d816f118e0e3c30c829117c601d422040178022005c1de401d9e0635b40d5401b851a2f92001cbe5175e32cc0018be10776070c2c7892b184a05ec0bc801b09322df446281bd0f621eb42d48ba50ab608a41d18bdb060a145c13a82f100820a84003401b9762070c4958b5902ee2f9c0a584f7053216a4248840d0035001e4958b9b059212f4179815f013a080c2e487550c0a051c3e1868d0d32001a00dc3a3076208e418985488007000c659401983a60e2a001cbe10776070c2c7892b184a05ec001849916fa23143d887ad054212f400d8019007a01244f48457012e15bc1c6851f013a0bb200dcbe10b1e000c0e1849912562df42d487ad0f620a8446283bb00362f842c78003038612640de892b16fa2e6c2d48ba509221eb43d882a1184a141c0bc817b059212f446283bb02960074144809d0b92025c03181230262035c4f583a2803b16a41148be1077600744f583a2803b23145be892b03fe016c48780d7012a057c36c81e903be080c22c856302ae01941ae401b81fe035c4f583a280072f9c1208fe71e2e2ec47c881c30b1e141c72783091ece15147818179200a37b40ad8e790b522e945cd8e3702b205cc7a88fd5044a000c00e801b07c609841f382e1080215ac28784350b060ee42e083670c0605147318e6506e635fc30484ad117227a448342259e2e066c6f6815b1762070c2c7850717ce09047f38be107763e44184892b16b23d9c2a28f0302f240140bb8e79044a156411c82330ac6155c27883e304c20f9c17084010ad6143c21a8583077217040ce83668ab305dc6128225041215620b9c5a902ee05cc1de44398afe100424584388b3f13d4210458f975e2f8c0b981770b1e16a22a4cbe70a92015229fc2e10aea0ffa21dc2e11eb610047b7856b078e143a14cc1bd089a0a6421d4225844a06f4226843b0bc60e82183c373060d099629f826483573c5c5d88e790355161e18a860e85bf401416f44278c1e175a136c6b9084d070e5f08bb103862eba0d5c5bd004606aa0e1c24f0b3e09b40e1817703d915364938bf502be2dd42e54369917e0d8a03ac07501020da2275c4eb0a9902e605c8086838705cc0e18222896f264c12b413d901a04f2245c4f909150dde27c85ce85770ddc15d437d8ace35b416c437786ee0df45f943c597c60a341e284b6895b161c48a84ac88d33dbc2fc85b488b727a422d82588803100423443ff87fa10d4145850f0ad60ffa175c07d05d5163632c82588937059409d44038802100c1208fe487d73f641f54085893602122a4c3870ac6108228acf0303a913fe45f80d889f70f9c21a84dd85c2143c240c3fd0ad611a614583ff9ffa04ec16f8164826f3e1409b439b87363fea0e2c1c507fd100e26e83fe87d713747f743c79eea3e2a1dfcf7307d50c767b98f8a8017002c1df428ba05a100a138d02d04e10596816828a8107020c18e4089811211a2031c4ff00c5004e00983bc825f0594097434d89f62f8211bc23717cd0bfe2c683c685030cdc14041e1869a2f920d2c1a505fd062e052818a813700340f040998136026220dc5a90a2906960ce81a4808f011c1b4406381da02444f58062832f0cec0cb43e9854a0bca024cbdb01ee01240b441ab8b7a106c2f9847d0355043613083e8820b04342408104896f073424280810be9024e1fa8407089a024a243cbe1051a03021e3c4b70a920f1c132410d820a121c086451b8a36159a25ac561095106ae0a081aa891712d424584c08b3700fc26782830b35150e2cf854281d73c3478f80ea825f08d401f812e8c27399429b8e628047008c01085508bf3028405183a88be702a405583a88037006400d85508bc701a410245759e0609a2029c053039908066b681c117b20b6c10044659bda11942ba454387e6150a24ccb7d0a710dd61c88f5a82fb393c24c40ff97ce23141ba80ff02f90c965f0832509f50c2e0a1830b0ba5050e2dc81428a870ce42a184708b5f005c29a44c78b7a13020d4c54706b9050e7278e57028606a21fdc315057d09a6785826884ff393c78183b904fe131c23282bf1e15015e5f283fb17c212e402b439d92520e7224cc5b90b5d09de2dc827684d3126426341439c6e0b6a07acbe708f60fcc0a1855d02a1) (ReplayFast.packedGroup 6 0xc5d885a9175e0edc00c83a100d60cec25d804906be2f8200ccbaf176216a45f18be1002e0064002833517b500660cb8523089a154a004c3d10b320022002cbe11762093c0e18baf0b522f9c0a58019000a13dc00183bb013617641d083b100d6141c22684910446154c2068239005e077c2278557090a2fcc0c88139098a2f9200cc5a9175e2f8c00283b707420cdc19d8be700062f941fb835f17c100165f08bb11cf2070c2d48ba5173637b45f3800317ca0fd403280450a0e24ac00281bd164e1ec43d682a1144a093c28983f1059200742e085e102ee154c802824107ee3f54781854506123d9c78b8baf1f222e6c5d285a91fce37b473c8515077200e45938e370a0e393c49583091ece2ebc7c88b9b174a16a46f68197067601ec03b801917b635f404a8457028a0e3c1b283db132226542e882af0abe0f9c2198d6d05c23c2c16c843880733d4413083e705c210042b5850f086a15d42c18f2d0be60b14219819d07b500767278ded02b60d9c30183991cc6399430982af10520d441658416800b2f840e180450006289429c8b6f1762141c5d785a91c6e393c49583091ece2f9c5f283f1200a09041fa83f71faa3c5c7c88b9b174a3f9c6f6815b1cf215140378bdb1afa27a40a283671c82170472b851500723d4438e800508fe2a9478185b30772113420381d3018e025425b801d0ba20ddc02c8f2c803b0f9c17084010ad6143c21a801d08660b1422484de803b3c0c71b8f171bda3c2c2458f1f003900160e18545176239e402285071bda056c0018be7175e2f94512853900de35f40a283670b821454727824f0b5238dc7208e5717b62dbc5ac892b06123d9c1f8900504823f5478b8f91174a3f9c03a8177044e042c002859500fa2f6c78b8acf1e063c2c78f85bd0be6011a03ec377091613ea03acbb11cf2070c7f385a9174a2e6c5d78f911faa2f9c0018be507e209047b380450612141c512853916de01bc6be8ded02b605141b385c11c9e38dc7208e570a8a145401c8f5107ee0ef202cc2c5086500e68028f1704c20f9c17084010ad6143c21a857508663994309803900b2160a022cbaf0b5201144a38be3076e0e82032c15b1c6e0562022c1c3175e2f8c7a98be700062f941f8900504820fd41fb8fd517623e445cd8ba50b523f9c5128ded02b639e402287a10f621eb459385e11c9e0a840bd8177097638dc16481d3032e01f403b81591ece2f6c6be824d012a05141c783db034611444d1899d0b82157c1578515086635b4130857505b20efc2b3809c808b01140e18003144a01945a08b6f17622f9c5f2824f0b52052c1b78be318a60fd41fb8b9b174a11fc5528be10b6601bc2ef844d080e074c00c8bdb078608a4063807d012a093403a86d903360d04463898b016609e203ac0db058e14dc41082cf118e066c1a040458e3a2f840e180650906393c0018a2516823d9c6f6815b17623f9c7ea8be717ca09041f89005175e16a471b81591ea63c5c7c88e790a8a01bc5ed8d7d028a114472085c11cae145413080750db201fc0bb8045000a15d41df84dd1bda05147208e571ea62f8c21a831d1ef63df40948f6f06fe267c2b08f5b08fa10cc1be80ea80ff000c5f38be5144a0fc45f185a907ee074c1618ace800b37b421983fb0ac200146b6814080eb3d4c0e18545176239e46f68fe71faa2f9c5f2824100060fc48028065049e2ebc2d48e3702b605645128b4100de35f40a284510b82145413084831c9e390472b8bdb13d23d9c7c8807502ee089c0228445021602dc18b81f907ce10cc29f4075849e16a45f1800307ea0fdc226840703a6124411480c700fa042c06d80b7012a0934092827904ad01be0a5824f0a46024a032c24f0e3a2f840018be717ca2f8c0e18baf00ea1f2c73286d90a5e3d9c6f6815b176216a471b8159162a05bc7a983f1200a090462983f507ee3f5478b8f911fce39e42a2801b05ce01bc26580650446177c2918bdb1afa05142288e410b82145413080d9035e2f9c0a583b700fd03667278e57086615d41df82e1080215ac2878435063a0c5c7b785f91eb616f427c8f1e813b3c34269843a80eb2f847b38ded02b62ec40e18baf0b5238dc0ac8be70296000c5f28be300ea2c540b783b71ea60fc4802824118a60fd41fb8fd51f223f9c73c8545003601bc0328223044e177c22282390a4601140d780b717b635f40fc81cb028a114472085c10a2a09841f382e1080215ac28784350aea10cc72b8e4f00ff073c0eb80d90cb6231c1c78341042613d403f84a280eb0fdc23f8be10b660bac203406f97c605dc25d81d306d501b62d98be08007000c5f240699fb23ff4235827105ca05942d34051a00a1002001c0031965011e4f48f2b1e5a17e4264891f11de07f41ec816d024900e6294881f075100c61b9851a803f3dec7be837f133e0c54183401589c6047a001c01f002a00345d880030b52177a00fc1c3003e2df45d78bb1000616a42f0849917c60edc2a5826f009211145f08017089a0d7c30683a3024e00dc291833d13d60a740188bdb118a08f402d860b00a2110c32b811711c22b041508155006b10f4092401f97c22f9c0e1801f16b224ac2838bb1000616a42a5806d1e2e012401a900507762ebc1d0854500723d4413782330472178411d85391f2237b40ad8e3702b2393c18482411fce)))) (q (q (ReplayFast.packedGroup 6 0x2d412a802b0f5a1b4c01e408b97c204342838be3011504360458baf1f222ec47818be306123d440018ded02b618546ff80071c9e15147b38e79016217040248515021a10d428782d51c6e3c0c5f183091ea23d9c7f38ded000637fc7ea856b007213f47b781c10305045627e8f6f0356066a05ac8e307762f9c21b84ef0c12231c45f842506c6045423d85f1054a1392045c3bb094a1284255817f03022f9c00d81d9035e238c5f2808b17b609440cb8135016a231c0d8890f00c60dbc0d082a505f2048a0d0cbe708f6165a045cbe511c612845f38611086e13bc46381e3084a04b425f829e80f72e043d0865b011501a66ff8ded0b0a056c18a860f1c6e09da032cbdb03420194034871706c5019649e8b8117b609cc0d0806910e601940ab85ff00f60d8a0e9cb4103e6073e4a38428838f1c6419889c4838b2f945f1812d132e18f415a81850556040a0e1c0d501a21f620dfc22d01ad06c649e857680ef10d403b806e8357393c6ff8d7d0b0a38dc16d4135832e04d20d4c7ad0f6215a4304850b0a3e0d8c1f680410ae1065623a843e81e711bc079827d04aa0b02090c21f007502ae5ed860913b604841b480aa82a32f941da81a907c1048632882b7043504562078120807b08a406d402b8376088c5f3855d034a0fc44848905118e045423a846f032a054401d81df070e11dc14f84e7007a04040d584b3005610341e080ca83571484141827a809f013c00741a58792132c2c482648317276c2aa41198f120f52072c87317522e7c38e86090af2185c0c5815708da102423783110d6a153206ece4f1bfe37b40cc858507f502c672780b0803b238c38e89db17b60074304850d01ba14f2058ce37083101160228be3173e2ea438e818b13b6249c0728255045202c421681250fda2d6418640b190c21c74058816d0fd61fb456c849e81cb2f8c0c589db124e13b4216812516ea18f45ac8119070627343f8824281bb17a406e80e506c5068e36c8524833f3d4413484671ea22f8c21a831d08d20a6a0cec2d3005e16742f984de81a705ac0f740ab97b6278c069408b8156029c05188730115055e439847282971c740ab40e1898e052c070419b8b6a052c0b94199837e37fc6f683150b0a16c20c8cd7d17b60c54100418f9bda056c0378467062a109a0c4cded02b615d421985870831061e3d889451681060e78b83fb08ce008a0a2c31508323c5c16d830b077215d42c184b50b7504f60ea8315028504d614084b280633c5c2ca80ea8047011c2da80230be600c2024c5c1009101fe0e285c5038e04d40a2813b02ca04f47ea839a809315d403f804880170634005415f84ee0afa063c15f17c901be21a806f0612031a075cf1701d63c0c233410b9e2e16dc085417b8b3a01d20bcc015028105de07f8269062a05f20b9c2e306e9057e0a08fd4808f3c5c02340159e2e00520a0c3eb080604bc09d814102c90566287812f0ad604e424d4141827205041208fe508a5055e1688c6302e1052e01185f30b0104ce17183751edd042e78180e0820b3c0c06c40c79ea616d203ac4c7018e01bc287856b027204147b782e107fa042c09d81331ff201d4229414786ea3dbc18e850f0ad604e4085813b02663fe400a8452811b15ac7b7813909fa042c229813b1ff204ca045c41f024a1bac4044089821604cc09d4013811a022c044400989e6094c004400d801a004a0a2cfff04e105067ff82de827b3ffc17241399ffa0b7a09acfdb1fd504ce802825c825f4014145410ba00a08fa083c5d1077d04161f283be81ff09841df40f18ba20f9a075c3e507cd03a62dc82fc81c30e4426040d987223d72063c5bd1eb902de0c18be6816b0a1c14a403980722f92058c13d17b902762cd8be0802300442d7409b854e06040ec4097850e0aea026c3af0099024e4a3893d091d01fe2b0843280fb182c078407b81c21bc4058403997ce3f9c12083fd007101d627e85ed00e901de2fc831680eb0e5c1ef406f833e0f1a035c9eb07a6035a034c9e9128613fa02cc3cd00b1019649e8b810b9501861e9826680b30eb41d5404d87960e8a024cf170b820ee42ba85830866184c254404781d63d6a022c71d0c2d00fe19f822a80732f947ea824100d100d62188124805f3c0c0c7401d8af62f6a00bc3cd0551005627e85e7070a0e4c1ca4007831a12c2001cbe5000608d45f0803f077604bc2678070800b0b8480284350a1e3f9c5f38be51faa09042404003838600540028003144a2ec424c81bd0f621eb42d4824f016a088c00b82a117ca2f845d7855b144a12641dd83a317b606f438e822913d62f841dd892b174a12645be88c5060a08f402d82f10082001a00cc45d08bd005e5d881c30006001400a8baf144a2df449585a9093206f41278223174a1c7411480b509222e6c3d687b1118a0a845f284bd05922f842e6806b097600bc00c88c512562df45ac809713d2116c13a80d7073a25640af86d9002d00665ed801913d6241406b860b026202fc0b44019976206f41278223033203a200bc81d0565005600a8be3076e2ec400c80030b52106c035833b097601241af8be0802b006447088e70a3e2f8400288c517c62ebc1db8bb116fa000c51285a908362b040ba8017035e0cf412784bb0886088c0308be5002a0ef4305804d0946241c2c88bdb124200d422d401997c6) (q (ReplayFast.packedGroup 6 0x10642e981b50a2a17740468f91015635f424a8017109e009a019cbdb1afe0944019849517c62f9c05484df008e213c19d83b700f9011e7b38f53000637b40ad86151bfe001c18a85850286393c71b82db00d216ec2ba8435001606d428a85dd1faa06cc07e8fe71cf2159c0238f6f039215ac01c8137072a35b40174033824a22e40318be517c206bc2f2811a804f2f84013401797ce098c5f283f108ea0edc13784a70066005c14f843f00aa151c2ab849d0c32083a055cfd51fce0c546f6858505b616ec2ba84350366143c2b5803909fa3dbc0238d6d065502365f2871d06760edc5da826f0352111403ec02717c100f65f183b702a600f405285ad00b2105201ec01d007a00740d688c7117204945f38be507e22f8c011856d17c100f65ed803d0ada2f8202ccbe1011200fe00d84c305e500f65f18be5076e00f45f1819717ce00fc5f0884f092a0edc013403f97c62f9417f8be704de08cc0158be0807b04942d5811a804f2f9425c828d025a0fc4013848709aa153c0b7852f01b500ae5f283f1051a12e402c8151095d008e1db815300461334202802b17c1008e5da826f088a18242c9832d0156034406a87ad0ba9007600e803d17ce000c5c0871d0c2e02cc5f1892b03ca10b41c789eb012a1fd43fc803e803b2f9c00e803d00fa000c0598be317ca09047ea83091ea23c0c5f08d7f1ece3f9c5d78f91176237b40ad86151bfe001c00583150b0a050c0da85150bba0b841fe8e4f03323c5c73c804901ba38dc21a84670046143c0464089814202e203ec03d17ce15740dd801d1fce000c38e8be11e060eec2a28baf1f2202cc5f18b5912562f947ea824100fa239c16183a3166a02d412880e3051e05342818351165101f65f38003003a00f438e80b317c62f941208fd506123d445d78f9117c215147818ba50c123d9c6f6815b0c2a37fc0038e4f1fce3c5c12481ad1762112c56f88c7117239e416280f50b8212a428a83b90bba160c170843507fa143c2b5813901123fe4229807d09f902d65f183091ea227a400186091ece37b40ad86151bfe001c38e8d7d0b0a04f42ee82e107fa02d410c884f10da0c3c0ee82c10a4e1b4c25b81c3024902d60018ded02b618546ff8007062a35f42c2814317c60c247a88f671e2e39e406e8467033e143c2b5813901123fe408a845280fb3dbc2da846700fa10ca059c54317c901462b58050807b000c00e8545011600745d78f91007a020a045cfd517ca141c7a9871d0c2e0c5c7b38dff1bda056c30a818d062a2ebc7c881c101d2022c73c8bb081172f9c1208fe7062a170428a85dd05c20ff4097813b02ca04e42b5850f086a15d471b815e81072f8c1848f51000637b40ad86151bfe001c7278f6717c215147818fe717ce2f947ea8241176239e42e085150bba0b841fe812f0276059409c856b0a1e10d4024807d9c6e106203ac0031e063c5c6f6815b0c2a37fc00383151afa16140a183b90a8a04f47b38e7901ba119c01882e107fa04bc09d8165027215ac28784350356038201ec003003a00f45d78f911fce2f9c5f28fd5048201d42fc801f176101d65f38be504823f54001801d007a2ebc7c88fe7062e010c5d8401f9e063c5c6f6815b0c2a37fc00383151afe16140a183b90a8a04f47278f671cf2010c06e8e37003e119c0bd40439e063c5c6f6815b0c2a37fc00383151afe16140a183b90a8a04f47278f671cf2037471b846700620b6c17080e107fa01dc0ac403d803a2ebc0018be10ada0cdc4a381af07760e8c00d871d0c1211b403a825101be00f404580430a4e1e2434d86950d4201f4149829d05e60104059407d81422f841dd871d0492021c47388e10082147c0aa80830195010e001871d003a2f840d78baf0ada251c304846d011637b40ad86151bfe001c7278317024a2f9c5f282411faa2f842b68947001a06bc7c88fe7025a02a426f807d000615147818ded02b6185438e8249176239e42e08e370a2a10642198042816724841b6408b8c1222e408b8907131a244c48a8b9b044101f6149806d097e01f429a407597ce00745d78f9100062f941208fd51bda056c30a8dff000e393c7b385451e063f9c78b871d062a35f42c28143027a0ee404585f90a4e21b473c8e3701ba119c03a81910b39022e5f3801d175e3e445f0856d035e2f941208fd5128e00347f3871d00ae06b425e88b900da12fc09283bd025a01f602e854e80af0c5c001871d0c1211b45d288e711c2147c2fb805700063c0c6f6815b0c2a37fc00385450b0a04f418a81430692010c6b6814e80af049445c8907059624545fa8b9a80873c5c1dc8f6708ce00c417083fd025e04ec0b281390ad6143c21a8541098e3d4c79688ef07b100f62228229019a00ae01b844c804b2f940368be107762f6c128819701da047c02e80250a9d00765f0817f0302022c001871d03da007430b8b810316015a00ec003030205fc0f68be5127a07ac1dd83ab073e0b0c25284a109562f9c38e81bb0aba11c42a18043034205bc5f18b9f003a094413183cd045200ac5f3826317ca10dc5da88c7032a0fba015c02b087e02fc23a88c7016608c403e84d6805712343d48ba5038a17ac174814d017a092c209812516de0f7448982cc803b2f9c001818102fe07b45f2854317c612ac0f5847102de06ec1cf82c30e3a2f6c0e3801d0c12) (ReplayFast.packedGroup 6 0xe9c1898305176210345f283f1097213a423a82f3084211dc215843f01dd005e11c837a802300440dd8017002200745f1892b0006081c38e801911c6239c47082ad0586116c047851d17b627ac12881ff00b60b041a7401996fa231400c81b113d62f841dd808e803b004400b83b706720af41d28019918a2414303820716fa06fa008c0170032009c5f082070a0e2f8c012871d16fa23145d7801d002209245f2829300da1132013c017040e00642838be3004a28544628237175e2f845be88c500360074018402591ce0a840d7858c80332f8400b8a15003206f424c8be3076e393c0018ded02b6185471b84191ea606dc6ff8007175e3e445be8207118a3d9c78b83150a8a006c00e83a3035e009c1de80d708862ec409380c1006e3c0c47083a91cf22f947ea84c509960bd4024845b07c601e429880ff17b635fc18b82e107ae161421a81f105b6060c28785671ede05e200cc01716fa285410388c5005e005c5be8a15118a2f8400c8161004a06bc013805b042e2a9408e8034804b005c50a8003175e2f8400c8161004a00cc24c8f530a8a3c0c6f6815b0c2a37fc0038e4f1f223d9c78b871d066a09245d88bdb1afe2f947ea82931cf2065c2c980110b0a066406e806d0b82012471b813d02ee119c08f818305c201dc02f805d1ede143c10e8085018d00be5f18b591256061c15080d717c200ba01ac6010112241a019cb7d040e23143d882a11662035c0d7402596fa231400e4019876e2df450a8207175e231400d801900362df41038baf118a1c743d487b10b8e0a845ed85930022026c1248b31052601ac0124019803a00c447388e105420e8c0d781d304b2116c5d8816f17ca02540618bdb081a02ec128848d0ae60f5c1148019047210840f0835d0a5e14440fd837880631c7419a824917622f6c5f28293081a065c2c98011091a01b40128239080e047c1eb83cd00ba17ba00ec02f01262b0c06b4017802e00745f38031006608bc5d8403397c624ac001871d17b6096c2938351165100c62a18be4802f000c01880170a8a022a018cac3002e000c2838be3035e2f9c38e86170f422e041db801d00622b0c001871d0c1221cc2838be3035e0edc3d082b9003e09440cb802b00f900c65ed819704a200ac5f0807d012600d2013c93d039d007e32d860910e606bc5c08065056e10a44a3838e802f007c00b8baf1f22020a00fcac3003e029420b8089154d007e00b8be11ece007c1848e4f000637b40ad86151bfe001c7818f51004e2f6c71b8d7f0b0a051421a8545027a17747ea81b300d203f45d88fd5000637fc6f685851e063d447b38fe71e2e0c5473c81831ede07242b58039026e0e546b6819c805f27ac4ed83a6804f005c00f8ac313d206b421788b9004e022455340279172231c5f08b5912562f9c1a8812506de18f41a98be5030a0fc425c861907d1005e00e802717b609440158197092a005c5f0801b003e2f9c38e81af005e009c0018017003e0c247f38be711c63e445f28fd50482010c5d8402f849200bc149857d05e500be5f0801b0e3a09245f2829300da0bcc25f8407005e049445c8917121d00be5f2812d0c7a040a015c445109e089a013c003002e2f842a28f03076e007c1848ded02b618546ff80071ece007478b871d175e2ec47c88e790b8214541dc8033066e3f541d180270bf2149c078832d05c2113401185a50a1e039c21a8d7d098e03742334027803e24ac1a88b6f17ce2f941208fd500660cdc0018017175e3e445d889e90c121c742368ba517c2006c1db801d1fce0e8c01380571afa039c2d284a6804f1c74217824905262b7c20582f280473f9c5f38be51faa0904028401797ce007c4958b59003a009c56189e9035a10bc00b88b90112248401f8be0802f007c5f3801d00460cdc0018bb11c6e37b40ad86151cf2059c6ff80070b82145405883091c9e3d9c7f38f17062a06b446388b909be049428c8433025a02342ca80311faa3e4400b82e11afa161416d8567021616dc21a850f0ad600e427e8f6f020a35b40174023858606b446388b9024a2f941f880230ada2f82013cbdb092a08ec013833706ae0d641ad8be117ca0bfc1f8825104c60edc25c84af06ba136c22a80fb0a121344226803b05ad009e5f38be117ca0bfc1db801b097200ac11980f90bd60ca406482d6803f000c7f38be717c6009c4718f91158600f42fc801f1c9e000c6f6815b0c2a007438e803d0a4e38dc20c8f17004e2f842a285f907c602845f38be311c60edc1d182c3066e2b0c7818f911ea637fc0038f671fce21b41968be51faa39e422682410b8201242d283b9020e039c1708d7d07fa064406e85b7028d007e5f28fd50482007c5d8403d97ce009c4718ac31f22000c7f38317007a2f9c00e8be3004e238c1db83a30586251c19b8be115863e440d78fe717ca3f5412080571afa039c2d284a7176100f65f28fd504822ec4021402797c61c74013824917c20a4c00d803d0afa0bca01ec0270e3a2f945f18249052601b418b8047066e00f2023cbe3006500f65f38be504823f5400e8fe7175e2ec47c884a700e900ce5d78428804f2f8c01380a5082e15f402c402797c600f41db801d062e00cc18b803d003a06b445c84df024a1464001812d035a231c5f1833706760edc7a98ded02b618546ff80071c9e3d9c5f3800b1c6e))) (q (q (ReplayFast.packedGroup 6 0x160118099175e0964012803113d60742000c003001a00140a5871d02e20954168860b0122081c36c87850262001c0dd822902da162c5f28293015a08b4000804b063e048a000cbe50376285437680b7079e150c0004007800637b40ad86151bfe001c18a800d000a052c6bf85850286002c0da8f0303aa2f8438e817104aa0b443058b7d026202442a88f6717b6081c7278613175e3e442ad8f17118a181c1dc822d17ca3f545d881691cf203dc06e8e370252119c23280eb098e159c17084350b3a143c06c8f6f09fa050455384b9002d0016001800d0f0a1c74002825504a215e45ed400597c200545f38005077615740dd800d02621c74114816d0b162f94149804107e60694178831f06460c8400c8149003a0054006813117c20eec38e8005037608a42c5804117ca0bc40e68321064605b414981a517ce00242ae8bb500e2043c206843f03b614ec2108214803b008404781ed060601c410885a4802b2f9c00280b317c624ac2ae81bb001a1b643c2871d013e08a40b6858b17ca0a4c000c0410006027c5f18b5917c20eec09882f105de00540c2852d027e057445f88e1000100562498607056217ec3be401197c20eec098871d034605b4020844500a60bc2002c545002a0c247b380031bda056c30a8dff000e393c006861300223d4400e8baf1f222ec47ea8e790b8238dc28a81890bba001200ec71d001a1e1404f8be1175e15b45538be10776003438e81a302da0104114802b037206dc0c084a1023e019c177401797c20eec098871d034605b4020844500e1004638e800d0f0a027c5f0801500222f945d78017052601b41dd800d0e3a0a741de8041036e007200bc00d0e3a068c0b68249008211141aa82c280231c740068785013e2f841dd8011175d00565f18be717c2006c00a8be517c200245f183b7001a04c438e8285002e007c149829d00da0bcc020844d078a162c1228228802b2f8c1db8be51fce2ebc7c88015052601b438e800d0f0a027c5f0856d066e1134114858b00820a7200fcbe1076e04c438e81a302da010422285650a6616fa00ac00d0146029c5f183b717ca09ac001871d1e2e2f842a28f031ece3d4c6f6815b0c2a37fc0038e4f0c260c540d1816d0082111442782f10a66033473c81c106ca00a42e08e3702fa16c409e82db030609fc0c781cb077203ac2b38f6f0a1e167400a82d5072a01fa00ec2290b15004e38e800d0f0a027c5f08be3076e2ebc008c42902ea0cdc259802b02da162c020829c801f063471b8450801b004c0078be3001a141c0088be10776156c2b683a3068e27ac5ed865b10e62e045d2850508ae08340f28991132a17f4057819304da021a009c00d001e2f8c283800300262f841dd801117b6140429580448027003c5f1800d00060392007c00d0022000c38e8baf04ce018424489eb17b62e04439865b041a04645ed801f02490036007800d0022081c5f0801d175e156c0098bda803b00745f18be1077606ec5be812b142a000c38e802f003a2f8c5d88be107762df409580030e3a009c5ed8baf0ada023c1a2834313d612cc230825b06e100be1c48baf17362e942b6855b011e14745ed89eb08c2115c052837101e621940f34027809e0a9c2d0401d85ba2eba007c0031bda056c30a8dff000e0034008812b142a2ec473c85c102ce2ebc7c88b7d1c9e3d9c38e8be11e060eec2ad81d507462f6c6be89eb01ba00740068011175e2f842ad8bdb040e004c007401d97c63d44184853908c217741348435037a0dc4287832d05aa38dc5f28fd5003a2b0c0a084fd032204ca00ec003062a37fc6f68baf17c2156c6be858505b602945ed8f03176239e47c88f670e3a12f418f83730ace05cc7b784fd02822a9c04483268027239c470845a801f2f841dd801b175e28541d18be5034e0c14179400d97c200441dd8be700061c745f2800d0aba2ebc2b6807307460d145ed801d004100365f2801117c23c0c0b183bb001e000c6f6815b0c2a37fc0038f67062a3f5400688e3001d00367c880731afa16140a181d5004e2f841dd83a307622f9c00682851762004c22683050945004e5f38be100120a340178017077610340098407060a128a013cbe31ea20c245d885dd1cf20b8406e8269086a143c5618022803b2f9c01383050946101a009cbe717e6155c009801c804f0c64189841d061d003e007801117ca2ebc5d8802197ce2f841dd83a3074201341f981a503760024206842109b207ac18284a2801f2ebc7c88011001e2f9c5f083bb0ab60e8c013800d17ca00842038305094500865f0800f00222ebc7c8855b07760e8c013801b092e2f9400b83a1066e2f9c0048021089a128c01b830105f60c0c02a85a502020a7c10480ce80432f845d7801107760e84026800f17ce002438e800d00360cdc5f28017005e00842ab8bf3081a2ec2013cf030a8a000c6f6815b0c2a37fc00383151afa16140a181d51ece2f8c7a883091762177473c80dd04d210d428782d5004500865f0801717ce0024013802101020064009814904660bda017cbe1098a176a013c16b0b7e170c18f401d97ce0c9414f8be102d6044406985bf08c6138404b401997ce05ac08885bf08ee0482009cbf303ee0e04009400f802200645d78be1074e15b418d8305001e113403382f309722f9200cc011175e0ec45f3800917c2) (ReplayFast.packedGroup 2 0x55c1d98bdb016e00141f78543088e2d645f14005801a04c400180010e3a055c3c2809f06c2044c30580910aa23d9c78b8f031bfe37b418a815b0c2a0ecc0078e790b820ee45f0816303aa35fc2c28e3702be119c26381070dd602dc30384730fea1b642838be30026006c0378fd5036600142878f91175d)) (q (ReplayFast.packedGroup 1 0xfe40018be5013a042401680c480072f841dd83a1175d0006006800102622f94001801105260c7c2df807b0821000e5f280010f42003400186eb0e3a) (ReplayFast.packedGroup 0 0xbdd17b216a45d88be10002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8084810008090000000a0001000000000000000084004000890000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8084810008090000000a0001000000000000000084004000890000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8084810008090000000a0001000000000000000084004000890000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 55, 59, 74, 86, 91, 156, 173, 175, 204, 207, 215, 228, 235, 238, 243, 251] 0x8084810008090000000a0001000000000000000084004000890000004000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
