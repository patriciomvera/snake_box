import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1578fe)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d432863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2744a81d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc56831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1cc31833) (leaf 0x11b806))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x5d03a)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1ac2582b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844e899) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3544a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62ec59893) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21dc39857) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4778d1)) (.fork (leaf 0x15a2ac4682d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f636c6585b)) (.fork (leaf 0x1b62744d893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xea1941a825)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da39471865)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x15626c45883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d439865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x105145) (leaf 0x1d239454869)) (.fork (leaf 0x1762bc568ab) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x13225c4a889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4c839) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c63857)) (.fork (leaf 0x340580a012223846010) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e42c839) (leaf 0xcf597242))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2ac5382f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746689d)) (.fork (leaf 0x17a2744d895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x20230440841)) (.fork (leaf 0x1822f45d89d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bb)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca19422825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ce394718a3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469893)) (.fork (leaf 0x19226444809) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e22c457831) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61cc31833) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1622a452889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16e27c4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3a473867)) (.fork (leaf 0x15629451883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16224447889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1622bc5588f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1622bc1882f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433829) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14227c4e891) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b44888d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de3446788f)) (.fork (leaf 0xea1cc2a835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23bc738af)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1b22844c889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d236464889)) (.fork (leaf 0xde19c2782f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be35c63857)) (.fork (leaf 0x1a626c49883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023f460881)) (.fork (leaf 0x16e2cc53897) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234467891)) (.fork (leaf 0x1021fc3785f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1e634c59873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a81d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xba16c2a853)) (.fork (leaf 0x1822f45a89d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b3)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1d436865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x202384688a1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13224444809) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c457891) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61dc39863) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15229c52889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca35462845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1c22844e891) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128820))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39857) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1da2f4568a5) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x130830))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b235469895)) (.fork (leaf 0x19a2744688b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762d459893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x1762b45582b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c53867)) (.fork (leaf 0x1ca29451825) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c69857)) (.fork (leaf 0x1a625449883) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722dc53897) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x106605262))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e639471863)) (.fork (leaf 0x14227c4b88f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1d22c454889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1b235464859)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b839) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1c62ac51883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1a224446889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d44a835) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622bc5382f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1b435863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e2444788b) (leaf 0x12781e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x112a23)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1131ab) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x17627c4e89b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10615d) (leaf 0x1422741081d)) (.fork (leaf 0x17e2ec5983b) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c437831) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x85)) (.fork (leaf 0x16e29c4b837) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466891)) (.fork (leaf 0x2022043e861) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1b23542c855)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca19431845) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846f8a1)) (.fork (leaf 0x17a2744681d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469853)) (.fork (leaf 0x18624c41803) (leaf 0x124898))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61d439853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c72869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744c821) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1111b3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21dc33857) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1622b45282d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b62744d88b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x620bc1682b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3a472865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1141d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1762b4558a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1722644b889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c4b857)) (.fork (leaf 0x13625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ea2d44a835) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x102a03) (leaf 0x122894))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a26c4681d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bf)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1a433847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x11e23445883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822c456891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22a452889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b435865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c63867)) (.fork (leaf 0x15629c51883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c69897)) (.fork (leaf 0x14224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x110a1f)) (.fork (leaf 0x1722d452895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee19c2b837) (leaf 0x121812))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63d479873)) (.fork (leaf 0x1622bc5582f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4d81b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da39452865)) (.fork (leaf 0x1c22844f89d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19a2744680d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d432855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x109147) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10f1ab) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13e2744d893) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x10413f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023e460881)) (.fork (leaf 0x17e2dc53837) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123896))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422744681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2d45689d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b7)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1d432845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635469853)) (.fork (leaf 0x19224444809) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1e22c457891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xe618c29833) (leaf 0xba56d236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a453889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3a473867)) (.fork (leaf 0x1c22844e821) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x12223c46889) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1cc33857) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f62ec5583b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239462865)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba35469855)) (.fork (leaf 0x15a2744888d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1cc32855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ae34c63857)) (.fork (leaf 0x1a625c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023fc70881)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c64851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2844e895) (leaf 0x107607262))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x15623c45883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1101b1) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23a472869)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646a859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12222408809)) (.fork (leaf 0x1722dc54839) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x1a228448889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d452895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43b839) (leaf 0xce595242))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2c45788f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422744d895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844f891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235462895)) (.fork (leaf 0x15e27c4888f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1d42a835) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13e2744d81b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xda19416825)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xee1d439863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x87)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x12622c41803) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc568a9) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2744a88d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda19431845) (leaf 0xda1ac32863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18bf102ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0xca18c22825) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x14624c41803) (leaf 0x124818))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0x16a2744c895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ca354648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844e899) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1aa3144a855)) (.fork (leaf 0x15e27c4788b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1da2b45582d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1762744d88b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762cc5589b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xde19c23827) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x10f1d3)) (.fork (leaf 0x1962ac45883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2d459893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d439855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x109145) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15e2b45588b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1101d9)) (.fork (leaf 0x1422644b889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b839) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3646b857)) (.fork (leaf 0x12e25449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2944a835) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x122814))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ba2744d895) (leaf 0x105603262))) (.fork (.fork (leaf 0xd619431823) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bd)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ce39471863)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1922a444809) (leaf 0x12589a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722a452889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a839) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x16629451883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1a224447889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x17a2e45a835) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1de2c4578ab) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x720dc1a833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1822844f89d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762dc59893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3446784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b22e44c889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11a804))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1a62cc49883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023e470881)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc2f83f) (leaf 0x123816))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x17a2844e88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45689d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b5)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1b432845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469893)) (.fork (leaf 0x15224444809) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822c457831) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61dc39833) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a453889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a815) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14227448821) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e27c4780f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ea2d459895) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc39837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2b45282d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17627c4d893) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10aa13) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d2394628a5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b235469855)) (.fork (leaf 0x19a2b44688b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3946686d)) (.fork (leaf 0x1762bc558a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1722644a889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c63867)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023fc78881)) (.fork (leaf 0x1722dc53837) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021f43685d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e29c4782f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1c237c6789f)) (.fork (leaf 0x1422744a88d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2ec5689d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1be2844f897) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c69893)) (.fork (leaf 0x19623445883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3545a875)) (.fork (leaf 0x3603c0600b115c2b054030) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d22e454889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c71867)) (.fork (leaf 0x1c62cc51883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x16228448889) (leaf 0x129822))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ea2e45a835) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43b869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1de2fc588af) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce19431843) (leaf 0xee1cc1b833)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 120, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1b43584b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f899) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e2444788b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2cc51833) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d432855) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622b45582d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19e3346584b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0x2022043c841) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x10a163) (leaf 0x20238440861)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18ff1862e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca19431825) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x18628c41803) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc54831) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a32c6288d)) (.fork (leaf 0xee1cc31833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x79072)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844e891) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc2b837) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x17a2c45682d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762cc5583b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12681c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d439865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762b45588b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b22644b889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822e45a899) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c698c7)) (.fork (leaf 0x16625449883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c66851)) (.fork (leaf 0x104a07) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc71873)) (.fork (leaf 0x1de2bc5582f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619431843) (leaf 0xee19c2b847)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x63e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x13623445883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e22c456891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a472869)) (.fork (leaf 0x1722c454889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45b899) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c53867)) (.fork (leaf 0x1662ac51883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c69857)) (.fork (leaf 0x16224446889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1141fb)) (.fork (leaf 0x1722d452835) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x121892))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc5388f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746689d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xea1cc1a833)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(finish h)⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a432849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea394628a5)) (.fork (leaf 0x14227c4e821) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13e2444788b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762dc59833) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c658c7)) (.fork (leaf 0xf21d432835) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c678af)) (.fork (leaf 0x1121ab) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f636c698cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b633c668cb)) (.fork (leaf 0x108a0f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c4b857)) (.fork (leaf 0x13a2644a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x5)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043e879) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b9)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ce394718c3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x15226444809) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc48831) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c64869)) (.fork (leaf 0x1d22a453889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c4c859)) (.fork (leaf 0x16e2644b893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a899) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14e29451883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2e45a895) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622bc558a7) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239452865)) (.fork (leaf 0x14227c4e899) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea354698c5)) (.fork (leaf 0x19a2744888d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62d459893) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be3446784f)) (.fork (leaf 0xea1cc32835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc5582b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c6985b)) (.fork (leaf 0x1722844c889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea1541a815)) (.fork (leaf 0x17a2ec5983b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae34c4b857)) (.fork (leaf 0x16626c49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2dc598a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234467891)) (.fork (leaf 0x1021fc3b83f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1e638c69873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2844e895) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb215c2a853)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33827) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1be27c4d897) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x19623c45883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x103145) (leaf 0x1d239464869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b23544c859)) (.fork (leaf 0x16e27c4b817) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b899) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c63897)) (.fork (leaf 0x1a22c448889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023f4768dd)) (.fork (leaf 0x17a2d452835) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43a859) (leaf 0xced96242))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1de2c45782f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x131832))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3184b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e27c4888f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1942a835) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x17a2b45588d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1f636c6589b)) (.fork (leaf 0x1762744d893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x5702e)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x14622c41803) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13a2544681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xea1cc32863)) (.fork (leaf 0x1822fc5d89f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf463f585b90c150f3e5fa839a879b24640f2417182e22dfa1dcc1a9046d0ede47088e317250ed63058c250c1106260c481e8876306440f443af91a6315446843738fd60dca1c7c845161228f21c5c239170108d611a8b8087071cd41c0cb2b0ef90dee48e81e486f31cd41b5423f847e2e02149c3e505250dce4e785c70c150dc65bf80ed08ce059a1b7c98703d10dae596877c86d32c3c57a435d8d0607921a7c36506c2079a1a6cab902d705ac5bf434b96862c1c5568b6286932c0c58e833e868f1e94191434191aa314446c433f95f6317c57b4325943628740f2432391ca237c0f4431f8a62239444f431b87b2127a18cc97d130207a218bc843150228fa172c2e905ca075a176c2ef05da075a18ad007202d09de13b8e7c862709dc73d431184ee39e2184c2771ced0c1e13b8e74846708cc6c942ff8466364217ec2331b1d0bee1198d8c85f308cc6c542438486361216cc2431b050b5e1218d8085a3090c6bf42cf848635f2123c2471acd0afe1238d64857b091c6b142bb848e358215cc2471abd0ade0058d5685630a0468642ab8502342a154c2811a110a961408d0685430994675427984f2336a14fc27919b109ee13d8ccc850709ec665424d997a0a0c1268cae853b0a0c655429b96f60ac214ccb770539010e5bd804285272ca442d8a6e8523174c5a787dc851b0bd40eb428b8c7a18fc5c9428990822a04520428790822a04439427d9d1e217474842779ce20004739416782ce2dfa136c06500b509466718ce500e5091e6ad81f51ab9090e6bc86871af508ee6b48bbf1ad508ce6c3820d1b1103d66a58d491772349a005c00b1a72351a005c28701ea0a04687827f1a0209f4678827919c2090c11d824704a209b4119800b202a404c638400b801631fa119c233191909b61368c9684a309446524247848e32d211dc23b1989090e13b8cd281eb0a0413f826504f209ec6918d251a26343467e8cff19ea33b466d8ccd051209341218cad195e32a464e80f519350a2665e861d19710a1e140827f04ca34d469b8d27050a347c6868cff19d6338c5d68ce4850b349c6888bb71a250a0e1418c9903da326a141c24319390a0668182011a0909fe132827d19dd099613f828104ca09341218cbf198232e46568caf195232740798c9a850309ec667427f84f2337213ec27d04f609dc668427d84f2337a13dccc70006332213cccd503de335a13bc23b04ca330a11dc247047632ca123c251048e328a128c26d04a23252136c26d04ee404c8088c6e84ef002c63e426d8466322a132c23b049a32c211dc24704763282123c251048e324a128c25104ca40448078c6c84cb002c63d425184663222126c23b0486327a11dc24704763242123c247049a403c8068c6a849b002c63c42478466321a121c23b191e090c123900b2012319a123c00b18e9090e1198c82847708ec121900d201631a2121c00b18ed08ee642823396f63202005cb7718e500260048c0b001508be0048c09001508b60048c070015088e0048c050015083e0048bfb0015001e0048be1001500160028ba3000d08360028ba1000d08060028b9f000d000e0028b9d000d00060008b9b000507d60008b99000507be0008b97000507b60008b95000507a65be8b79171d079e5bd8b77171907965bc8b7d1715075e5bb8b7b171107560058b750011074e0058b73001107460058b710011073e0058b6f001107165b2800a837f2cec00541b5958e002a0cdcac500150666561800a832f2b0400541959412002a0c9ca05001506464388006831f21bc003418d90da001a0c5c86b000d06264348006830f2194003418590c2001a0b4c85f000d0596417800282c720ac00141619052000a0afc8250005056e40e800a82b3206c00541559032002a0a8c69b000d053e34a800682971a4c003413d8d1e001a096c68d000d04ae34480068253196400141278caa000a092c6530005048e32880028243193c001411f8b66001a08ec5b1000d046e2d78006823316b400341178b56001a08ac5a9000d044e2d3800682231694003410f8b46001a086c5a1000d042e2b68002821315a400141078ac6000a082c55d000d040e2ac80068203155400340fd8aa6001a07dc54f000d03e62a6800681ef147400140f58a2e000a079c515000503c60038513000903be00385110009037e003850f00090376003850d0009035e003850b0009032600385090009031e0018507000103060018505000102fe0018503000102f60018501000102ee00184ff000102e600184fd000102de2758008816b138400440b189ba0022056c479001102ae15e800481470ae400240a1856e0012047c28d00010236144800081170a1c000408985020002043c27d0011021607e8004810703ec002408181f2001203cc0f7000901de079800480eb03c4002407181de0012034c0c10001017e05f800080b302f400040578176000202ac08f0009014e046800480a3022c002404f81120012026c0870009012e041800480930204002404780a2000201ec04f000100e60268004804f012c0024025808e0012011c027000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x157c72e42a58ab239aa14fc309053e157c72d429f8ab239a214ec29d05fa09ec6b882d6853b36546ce428385060bec16882bb1add0a0e6ca8d9a84a30a942a38251053e0a0c14e855a8be33ed455c8fb68a43285c333872d0b59147e3c5878f0f221e3428f885103d214fc46a851b0a41030e0fa80e7018517be12480d903c115ee000888110ae20c22bac1ef0af615d22f6c1ef00c6016a2f5ca01134e0e7a28cc1ef0a31141e10280d30a0e140a243c1f5090d14060f7807f00b513ce0f7850089e329f453f84f309e117a610789931415179e0f7806505c2016a2f2c1f501d2030a227ca01089d0a4e0f7842483130f5c149400980120622139c81504e50a1e00282868bc70d5c5f383588bc3183460d86128bbf05045dd814287cb0f945c04091840202422eec0071041174600088308447088c565422d845a2d022e4c00510e513b611784ec8b8b1f5c5c045c18fa62e02147c001051d158600185608b6b083c50545b383ea030a2d8c20d0d3916be0f7805a805307b4014416d82da2dfa07fc20d01fd11362268b84888f111c5c2444b88962e12224c449170916b60fa865c8b5708bc5b145a980122d9a2d3c7d9170108f611e8b808b4b07bc2ba44f58fb62e02270c7d117010af600484f484f70af413d8d531a9218dc6a5427b9a7209ea26bcf2509ae3c9a164cb810fd61382161c2c30592075a2d1cb2b0e6a0bc22d0c7e50b12183a219c5330865163e5a783988b170b6c1a783328aef27d443b88d88ae70f8c0eb45719326266c5c9456f889a2e122adc55b197509ee13d8d408a9f153c7ed456d8a9e3f62128c25119cd151e2a38cf68ad702740d3854383de0ba42a145699c321e4c70d45679e4a260c79345659c321e6470d45638a6a22822afce57102a39522aece271c322f7470d45319dc2239c77145258b3e01fc3be43c787322ed41d043bd864614c40f4416f82de2dfa1b5cb0716062e4a15fc2db073d0ade1d283bd07410aae5c0824904790a862ce836a850b11bc22842819702093c11b427f878e09962ce8620848f04040828898848707b4292423b8cfa1e343c0423386c60d7c5c8400b84760afc119824304f235dc12382ab0542002c132827f0502355c6ac8285056e344c6a585dd19c90ade6758cff056e344c6a5861719e90ade6868cfb1a1634846988d391a850a861508d1b056e03d469642ab856e03d41558d311a8a002c6ac42bf9b2a368211dcdb31b620afc11d8da2857f09e46b982d905fe0aa66ca8d9e84f30afc154827b1a8a09e41558d328553355413d8d391a8109ee13c8d2f1a5a0a141268d1684f309341508d1c849b0aa42ae855f04f209ec2ad824c8abf0944674455d8a8e33e22adccb70a9632e22acce63000e39922abce9d000a3a7a2aaceab10f63ab22a9cf5314023d522a8cfad15563eaa2a7cfd7161a3f522a6cff7045e3fe2158cfff00124002155c2a11a420ac42a3827f19f90a86155854d04a20a822a6c54719f50396072817302dd152670c821f1c35151e679859f19e900ce29a8b770065150e033805a8a832bec57e891d07a514f629989cf082514e6585872515f514c641f88a28a5b27644e98b928a471e3c3c683228a4323c45c9451f91a2236c29f851b03d223ac5c9451b91d2146a28ec5830ecd146e47781e88a3324442bf85748a2f16d42db81e48a2b1644311811b0f05144e28887a7076d14463d487ab0645143e03e81e685e32bcc62d8afa851b0bc414640a386a2028c1ab450d8c4a13e4285c63103d114260cf81a103ad141e5d781e08a0b034c0b981448a07081406981e28a03068402d44ff8126025c0eb44fd87ee0fd40eb44fb88a611645c844f98c4a043c31044f7895a0f7c24f4207840e079a279c6470c922e4a278ca8314fe29f454081e90c82190c5c944ef9f222a147c944eb970a11345f5844689d327944f98b92882b134420a44e38e2e1c545c9407580ea079a1bdc91f06f513865c086a50e7e1f4a26fc87d03c9137621a8a7889b70c8c0f48833114113665c088070e6a1f5a26bc98f131607a2265c4bf0651131e5e1816c89871e7c5c944b7950e2a2c5c944b39b9e3792105ce190416386a254c9f513890e0633e8380894716443c144a18d06124a24ecc150c55126e5c283eb08ca121224ccb8507d6125e2338484846f08dc5c04495965619f43be87850b2e0544249cb2b064a12365398c5114ed122e2338b84890f199432e4445888a2e1223cc8f508f111162228bfd089112162228b8489033efc1118fc088fb2f6411b43b182260ec223dcf2506ce3c9a23cc635141511de58f8b27076d11ce57b8c4715f911c61ce8bf1073111ae77f8f1088d33d7c1078f6088733f8421c444f93ea110e179839888832e042e38b4f0fad100e2018fea8873100c7f4443794fe29f45c94435964a2c745c94239970208e45ea823488671fac2dc860c885f05a40c28898885b2dfc20e841702d910ae45f88b1113906265a58b25101e2d9a08cc119031110a62f185ef0c4d06260c481e8884b16d42ba418d93c6273c1cd41898312063444c4423865a2f8c197418982320622210c1e9064621d4419889e883f22a445c889c882b068c24f44139136315444c440d931a2e4a201cfe5045a3f9a1fec7410e7e07921e6c91b07990f963ea8c470fb50f563108c250c450f4e39e873903c9) (ReplayFast.packedGroup 6 0x19ec79f867f06221e4a3d4c78b0f511f1660888a08f871e3438547bf805e079a3ddc5ad03c91ebe0f483190f57213c4bc47a98f222e4a3d3cf1d1e5d017602e85ae8e5f2e14162872e8f4b0104357479f87560e6a3cdc841113d1e6633381e48f2b2aa418f47938d0a3dcc3bd8f7d0f133e247cb437d86fa079a3bdc55b0aa6100c30e82a908720bfa3b8c78f03d11dbe1378b908ec70e7c5f4839a8ec337e4706475d913a312444f475b970a119c24247578f1e1e0a2c3c58712a516563c785950f051d562be85a48ea3026c1d5839e8e9f28f40a78a448e9b149c121474b82a204f43c247498c5630843124747908a040e44d810311451d1629786310c211d0e5c2845709d51cee31785930c4d0a1622b82848e5f1c5c5c2472d8a662aa444d471d8b32169238cc9db0a6616243fa860a8e2f11bc24247158c5e160c30747138d9a1b720fbc1f303ee059a388c0950132075a387c7e30dda1f72386cab9089106e655c846f11a106de0dc81b70d251ae635c816e8e1719f43c247098b3e1882383cab908911c160a08bbd028d1c0e14b836106611a3e191879b0d1d1c062708c390b891bfe0d781ad0d251bf629482428df713cc28481d700ae076a37cc25d0492171237bc59f0c411bd641b884b0ba11bce3ff880f086d1bc627c8625020a1b32377c26b04811bb635386a503c914ae29582428dd7032c07485b289e70bd404a84f28dd3032c2d946e78222046c31346e59632211451f46e38d4a121a370c5850c5e183a36fc1e90646214446d46dd948a290c420866f03d1062e521818b14791b6e5078a1103c91b6641d85d08daf16443c786d58f0e30d43c1457b941e15ea369c09b0d311b460be8181069d1b3e125809b033a0902366ca81150607a22bac58d0ae91b2650983eb16162bd2362c1a7034a1a4a35fc81504d61712263cb7f098e05aa2bdc83d0af515ce1f085728d7309a41388b908d6f1a8434e806b08451abe016809900511ab606a81448d5712c403383288d530a5414746a38ffe1f7c2e246a182e605dc1a74263849e098c2e243f381ce16ca1f8c3f307e2075a34fc1470d3b05cc0bb81e68d3701bc194469984d6093c12044f380fe018c279469784ba092426c46958b961692349c2cb059a075a348ca15142e0792347c3b70f2a0c8a31fca1502cb21542e8416182ca0584537434b9e5e11ea117c9cd045e1fdc1a543099ede3d2c184461f9e523ce230bcf071e35181e7838f168c073b9477c46019d7a3b422accebd1dad15562ac85548bff387c71a45fd9c3e38ea2f9c4791c11157e6fa8e088aaf37d470742f985f2379215cc2b91b8115466d38dc0860f0ae46dd42d19b4e36ea14fc27d0abe3b9a13ec27d0aae3b4a13ec27d053e0b441838e8684fb09f475f429f8a9e0a7c30b8e4c8a9f15343038e368a9b139c3018e2089cf11e43008e0a88f311e42ff8df688f30be42fe8de685f30b3c2f98dd0859f0ae417c8dbc84db07bc00982ed04d90ae616782b91b51083e4eb820f08f1016e0f7809300ca06cc02d4425923615f40f7872f0b321092250c0bf01761282272cabf0d710f2e5aa871c856b0f2c15a42a387960a8a13ac4e704e901162738044806b139401a424d849a18fa141c24d1a7a0a0c2a88d50859f0934167854d1a7d1206240854e8ab7156c30f468d9f1e3e72345cf8d1f391a267c78f9a8d0b3e347cd46819eea3e0a33fcf751f0119ee7a183128cf33c8c79a46739e423cd2334cf231e6519767908f328cb73bfc78946599dba3bc232bcedf1de1195676e8ef28ca73b7c779465185fa3b2213bce4104ed193e72182768c9b385c715464b9c2a38aa324ce171c59191e6f68e008017002c6ee46458016376a31fcd3d059d093631f824d1a3118fe68a8d2a85633fbc15842ff9fda0ac216ccfef1fe50aa67f68ff284f309e46e2429d84f2370a005c2790016371a13dc29d1b5509e631f82a905fe0b6413d82791ae918fe14e8dae8c7b0a746d642b19fe20ac2201cfe30805153e7e9854e8c3f3f442a7456d9f9e15b230ecfcd0ad912067d484808ab73e9c24045539f46156a2a3cfa10a8d0c4e7a8831286233d3c18844699e9a11a42a98f5888d311a47b2455f9d9e155e13e8eba85fb3a3417e42fb9d160bea16bce8905ad155674282d084fb0c1c2aa85571d0609f474945578aae3a822aac5551d5d09de72982768577394415d42a59c9e0a922acce4b053d0c1e30b83070ab239242af8e588ab3156473346179c66181e70e86039c0e18066f985ff9bc617f66e685f39b720be615c8da4859f353c14142b98aa217cc17c82cf1ada353415c45f39b2a36622a8cd3b0a9b345469442519952094218acca704a10ac618a82b10a9a3ff2158c2b120090c5618a85510a9a3fea2a8c2b1200512062408fbd0aa23eca240c4811f8d156e2ad8fbb0aa23ec22adc4811f89151e2a38fb90aa23eba2a3c4811f850c4e18985531eb90c4e2348f6886230c442a98f5a862311a47b343098612154c7ab430988d23d8a17ec2fd061209f474d43098aae3aa217ec5551d6d0bee17d82fd04fa3a6217ec5571d4d0bee2aa8eb485af0b5c17d827d1d2d0bee2ab8ea485af155475942d185a20b5c13e8e9485af155c75142d18aaa3ac213bc27705a2157c73042d18ab239ba15dc3130576157c72f42bb8ab239b2152c311054a))) (q (ReplayFast.packedGroup 6 0x18fe48c863e8b031ca42c0869487b70f6c15686a884db00341364701923a21f204bc097110d06ce0d9809d05ea14022c6c701170115e6394858d0af21a522bdc9070af515462aa8550940f2ca457e4a05961e2be2501cb2d15f127f61f683ef03ad27ce3958af493bf16244ef49ef8646279629788a0851f13f414749df908a2c644a949dd8d222bda4ecc901165220aa4e9cf3f0621274602080289397027c0eb49bf8d9a19bc51f49b78cce16b21f4c9d50b690f9e1f383e903ad26ce422872c8c7b18f433f404b859e0be425988171b690126024804b03bd0a66423829893633cac02ac9491e7611a2029ca971f250146028805503bd0136026805303bd26b640387dc91f71ccc39881e490ff23ec2a9461f9dc22fb477143098c3e0c221a1c3431e29137e43f84de93572dfc3f349a797021ff43f085c4934b27d431047558e46166c3aa404f83b6013c0f049a39c0a15a47068e229343027434940e581ca2dfa4cfc02f02ee0522103c205040d2676173899b8962127a4ccce191c3615943d18b928abb38a42ae8e051c1913de16f84d109ed264e3fa8992932b208c3fc81e89327273c299860c931f093c0a0498d928e3df23f3c46f02cd176e3f38aa70b5517662ed85d903c925fe14b897e92ef2e042ed89769317036c51d498386ae2f941aa40cf819a033c51f4075828a00e403a497f86622eac1954977817a02e44bb8b8092fb201c3be497b8fca162430549778fc61bb42e04975947e30b452249738e6a2cac57f487d942a21f24b8c0cb12df09640ed487d90fa1b62445c1e50d22222a4b6c9d113920ca21b9c53306e525ae5068b2915fd259e2ed837a92c70eac175876292c32cac57948379702026c41b495f93c60b6c1d0495d85b6026c1e0888c8a1718bc2854541965615024adc625183e18a203cc1db00f2077a4acc07f0bcd254669c80f4929f0b943cf48c58b9e1a9c2a2852a864f2314193492780de249c25f88c597de0ca245cc2df0f2712c4194477b93ae27845c945f18be23e2c34688fb0ef50c562f888b9118a3bbc77e8ee90f2509ee18a8db716fe368c40b827b1b7e374a33dc5f10ef518f645c867a8613231445c83088a8f17c42a34469917211a22aac3150c7915363eb855485af1f5c16b4251862a09442a68e3a85f71f5c17d46518fae194214ec3150539253618a827a8573094418a82b884f30c5413c427d862a1f5c128827c8be70c5412885f289cf0c5412884e6853f094418a87d7053e3be2183c251062a0c1a2a7c31504a2153a4a5c251062a153471a42f9862a094417c42cf862a094416740f5862a094407a4479862a094423c8e0e8c8f002c323455b8be2156a240c5f10901154e2f885528d032314340467f918a19fa188c8b906210c4e45c8f45062525264628f70928f23147b949458b7e170c0f2494193c216aa075c0eb0b6500e609f8039028924fe1e08398927b07a4366885114e924e655c84848ba3215c2e84933921e24440f2493188ce03a40b3492f965620ae584882a925b386410e8e1a924f01bc25f8326924b1cd45968af2857f0eac15f49239702092c11b49218756108a48bcd4b0c6e3522489cd110b7a344a410cf0508f62082486c6cd141a12323e8cb810e6a2e0426c880718721f42485ca0d0d9a290a482cb8104d608f247dc4ef1f2d225e7c888971f2523e62238c01089123d64f689c491e32dfc13588ef81da05ba401c4bf100523ae76a88e99d723b02473c77f187a1df2126c8070e66093246ec48d10b610dc5598a6e91a721d443c81e4836b1e3c2c88780833306640da8a76879f026c1258236873b0f3c1ce464587820b6c1a8400b862a191400588171b69002e14e800a918b3dac5098f6c862b35a406d8d6a84a3094429a831491733d244f18f468b9b17342cb85a4915700b422b88a781b204fa452c09b0f3d225e5508a9f03d11ab60b986ac91230eec1d1435d8b2214543be854506b9223e40c870303cd20e641c8a76911b0eac1d1488b907628f2443c02d005121ce31380fb0c4121c60f486dd1082063c451486f8c6214bc3a2886d983218323abc5910ead21ae3198635172521a631785910c55219e0398589084521960f4853f0a1900ee31785910c4d00ae015803b0051218e1e08a0106461f4c36f486188ce114242fc8a1114614d4555813e8527165c14948558fea14cc1da47f18c661fc4309484d8a6a00a2425c53f07ab16741ea484993fe0a2c4f584e30ac1017603d805c9073061c537463b8c7618e45c948379702093c1c54835970a20ce22b844690630b14417c3c1078d1e6e191879b03d11e4e77d8f0f1e3a1e4a416c32303d22104451482b941a2bda414cb2b0f851f163e288a2904f2e041358234900701bc40148259f0e3e52411ce190f3a386a410cf0909473c6479542838646148c251424d8b2e1df207ac24d01ea0a0a40fcec11da920762cb81e490371a840a3481980d60d9421148179b9205ec6e543779e4a0ddc793481183ce1a740178704901b1e840f4480b85520bfa402cdf11bf1200e06c81da8ff712bc24f47f99c321e8470d412d8f0604b43be45d190721742160c2c70582075a3fbc1b10366075a3f4c1a5034e075a3edc8d5189e235a3ecc53f11a91f5e73f88471d01197e32f85ac8fab2cb42ce82a1025a1e0a3e9ca010a7e0d023c9c6790696) (q (ReplayFast.packedGroup 6 0x1fee3f2891287cf0f9c3fd454f8a9e15323c4c685131a19ee3c4867a973b0c8c5ce4bd78a5e22725e9cf91150a3e4a4dbcf0b1e3211ec795425784ae05022bac683136d090e54481e50a8a090a288c80706ba172c2ba43478a220d1a5e8c5990b01180e3008602979b0f4c1494bcb93f616743134bc981a216ca5e3cbb3178d166e399859a977330d45dc4bc797722eda080c1010c1d27060d58735046e09245c0459b8b3627025e2ca01176d20f612e824909e9059641e81649787055c2ef4bc193fe27ac21b4bbf813e1fa2482cb81033a2412405c4810ada202a5dec1ad17412ee606e80ef17452ede01d8864976b03744324bb381ae037c5d1457f8afe0a4a5d8c0d701be19bc4854baf90862d8a0c3c18717352a7e0658a9e975b03bc06f850b0c56305401d4bab9c32086470d4ba9984218aa5d1c6cd14f21234428867d03d12e8606585b2973f19f42464b9d8eba14bc1de493f85ee242449f4b89971207a2574c32315d12e6e46b8c1511b52e662a286fc8e471c8c1494b6b91da07a2122cb81048a099c1c5476d8eda1da4537480b880610e4405461d8c3a10e2558c2f31061244e2c48719171604fa39bc25d04921702346cb6b0d19012e39b8913009509de5588b6b04ed17c65b585f0862b2ac45b583148cf72dac33d46039562180a128c9130e6e094232dcab10cb511ae558846a8573244c15c45f392261cdc2f944e792261cdc273430792260c1a2a7c9130e6e153a4a5c9130e6e252a17cc9130e6e0be207ac91301e912ce39b84b288f31cdc48984788c8f1cdc323400b8e6e002c6f68e0288072dac201443996d610e25cbcab11df52e5639b8dea971f1cdc6f44b8d95623bf212ac25502ea05125c5c9db0a6a182a5c4c8510dbe305446b4b87900e142c5c1c49d0c4d144e42d8a78868f144c1a383b696fb16e428586148ee31e343b84b7b819a16ca14fc5b913f61cec432427d8e6e2ac4489827d0c06187c14f4b798fee1b4a5bbc20b1c092dd67128df10abd2dce3338a0a96e308545c845378a6e1d322fec5fd054927ce58589f2958b03445624409961a10244228a4496df0f2415e40e18812102c19440c581c203142d94b6d81b22b1230fc61f1d992dae7ee8b351fbd1b46709855c82ff1b440bf8232843b183c60786128433087410c81e696d303341f947379bbe37840d5c1ab0e6e2e022f2c9db0bc92d9e2688728910726347c448819102220c0f24b65869e0caa5b1ca8114892d862ff854c80b701fc170805a8613181c1844975950225d25afc35917620d6a5aec0d502852d6e09f80db147d2d66555844896ab03440614b53939e278c1d042cf922634e448b82ce92a3244c4a84ac19bf638345604b4192923b62394c3df05e61fea186c30d06b51c9e393872903c92cfe2ce89788bcb14a445043f187e2179259eca7518a629da59dc0db01b228f259ccb8104922e040d48236966f00c44504b31854a388c71c4b2f8106079a55ac0551ef10d4e1a88bef06a52a1e41080548577067411e42a5956a0a9213bcab50c92384c13b8e270ca238f432c82bb08d6252432e8ed90c7a3bb43428efd150e19ea2a6cab50a992c8e55a82ba8c9f2ad43274b21956a09da13ecab504f90a7e55a829e963b2c044354b1b8b76273c4e2468d9f0a11a47c4868d0cf613bc7cb4b038082213257ec2490ddd2ba61a0853f0dbd2b7e4ed85330c152b66587890115ed2b4e1628acd88de11121b4c90906d12b2e5a7891515e52b262b38f14900b389c2ae856910092b1e25784cd05e606a424f4ac5897e076a561cb0d1616076a479cee111e63b8a560c20b1c4529c65378c6114e12afe00281e8957b097440a823c84132d3c4b942038412080c5c845ad8d0616b255dcb7f04d60dc255bc6430bd12ad6723825d1c8909e613c8db71b7d2ac677b82f71de91eee34887ba955b0b9c3cf4aa58ce2211451dca3b18c228f2550cb0d16120cb223fcb0d08fe2bea54fc19f07de03aa54bc06f04b2076c5e981d8952300c412c8146951f20544038238951b16744394a8b947e312c5214a898b96173c0f2417982f205d45c849c18afe1692048c9c110f60e6a026c1e7040e01b4026805100920242543cf0d1f2e3c747c48f2f13a62632536cb810136093c23ecb8108fa0e2a2d4cb310b5129965c082490fd208da377c19d0ddd298e40385b90c4d297e2dc87dc930f3cac79685671e2a181a206c9870819296603781da946b13c42f04a2f9702092c04d82368e5b20ec3964a2d8b0a18bc3084a2b87da0fbc4e54a2993f60f520c1c1e1175e078a0bfc17f03060d3a510ce190432386a50fc32f175e0cc250cc4bd09d928561a785e28c9b2c4c11646498c9a192470c8e1b1c222f747024a0b961628f24a3c9c91212271208ac60d022a182a424c1a904811f5e51e81bf14811bce5a782368de303442f246b98de61bc2340cb7f06c60d7c35086b88cff14fc424431386261a0216bc3130cfd0a9615282d6853b0a746eb427984f23762340c9470d0111a64a38f7e85fb11a47948f3c85f70bec3eb82fd1d95282617d8ec692930bec762446988d22522188cf410621272e04e89ca8d8b092c36281da937f035c4df49df87ee24ba48cc24b01361bba483c9db13bd1a6e25f869a8ba321d42e847d387821f4a43ec5b90ffe18cc3124497892e2e12351c6a31701) (ReplayFast.packedGroup 6 0x30c4522474387be1d0a642c77d190a1e12643cecd0a62180a642c1111071320e06c81449903276c294841298072e1422382cb059a300c3494c7f8e6a2bda63ec259114d20e653b88390e9607a263dc2cb07c2111a62fcb4f095122461d38890987321ec2234bf3970a317c5bf8c3918f62ae42338a1318da2fcc584487393f621ca5f9c5b9100e2eb45f989db108a2cac4b9851313de2d145a58a3593d628d44694c7b887e0fdc1fa87111559316638f87590da912ae0d18c590576211426882f3158e2c24279849f0d26283425284ab088e0f1c6308409155628041dd8a7f167613ec0bc8009000e2a442968b7498f316f412e821c98732e145bf8c79170a2dfc21d82cb0dfe30e45c2887b16fe119c4ed8845157231da61ccb81187209246334c7993b6111c5ba852f0a6a115c5558467108a2ae463d89db088e2dd4294852f08ae2aac4228c7898f72e0459c8c2d049216f440a815316122eb40a386cd131531e640385b917e62eb436d86cd17462b3c5224c77900e16e45d689ef941a2cac5d989ef174531d638f88070b721d1460f4c6798ce1ba2639c87510f23112636c3f707ea31b2638c5970c4131be0d1899c98db2e044e58b3892b31c444ac869298d727d440386d718d12f0e0168bc3110d12a62e984a898d30c8c36f853f06810c46795831098cf032c0a6814498c32a8c53e8a4485772e0413582ba98bf2e1455c8b7f08de313c43b884517022ce461685d7072e027404f881513ea13f45d68b09088e20d45748aab150628345224c598196030a51aca110d062e8c246852f167a28d262bc7e10c1d3156500894698a7282476c4981805e177a2c3c9810b0d2d360c986208b532d344fb85a8989f2c241044c4d967a30c2624c4b105be105239bc73703b530ae2358b8f1855091e29782470c2131160f286db0cce28f201ec03d09f92ee638f87710ecd144e595893d100e2ecc5db42ff9652144a154c2a905fd24f65dc893c98872cac5d9880718422f1c24e88b70ef229c2620c9cb15f9268e4d18bda92f7276c294897a987f03d41684c3d9db230ee7768b8e98732e0412489cb046d301e258806f03bd300675c85be979b0b7c1198356841328341044b999666216c53843759be237e42ab8374971b3c7c79745bf8ab214c45ff42b19f2a0ac22a6cdf109ce2d845bb854c8b3716fc2cd4b719c32386c2a48b70950b3e445428f9288870f04221495f970209245de8c008183030405c8bcc87e306ec00983f08de3273c4af45b790f216dc5cc464f970206a451743dd87ba069437842fb8c9e0bea590cb2105f51946327865088072c8432842a988060aa232dcb8d0cb52e565c68f0e971f2e34786429d853a2e5213cc27917292c8e71f8b2296cf37545c7458b8756162a1f3c1a307cd23fe6038b8082cb23fc0b2440995561022563c1a316cd0f661ec8ac696eb2aac422841295a72b4c5c24ab7942611324dfc0df137d27561eb845710c124660ce891887f3284c1fc44a7894e2e022baca110ae91c8e2be87229263275455b48c590f22312371c93116fd0f6e3988a110d061b8a16ec2dd07b5010e2a5804295832b045ba4c378d0625f62ce897c986713c42da8436986313c436685850439252e403829e8a9b252c2a64b3d8fda1f8421b47dd8e3e1f72421ce230bf90a9618c86cd108607a2128c25105491e0634182a08e431a0c390878085772e0412482ba90e71674599803b0c4e21cc3668b3d14f219f4429850a81ef03dc0f24c2d970209240d4823c9753142c5d4850c9857197478e863d1e5e274c3c4cf851eee13bc3c4467b8d0a19ea613c4b30aad308e4e98055131a3de47c48f871f2e3e54405c5530a8e202a421c85310861722251c4a306212e5e0a28ba5028509ee13d8b8e8adb3bac5cb44a78b72201c603445b8ad2388a21ccb7f1b6e205c13e42d98a16145c30842b18902151c201856d05b210e4158426188b6129c1d6826109d916062cb8580907f20fc46f88a0983f1b5c3e181e88477307c11d4bdf8a622f7a382c705028e036c51e418790a2061c53c4c219502214453c493d81e20374077893c84af05d412b4c1d88d23e2228fc7a913d6147a2bac7210ae92dae7708ee311e62daa60dc53f12b50406080860a98332dfc6db881709cd2fe66d18b7f1b6e205c5fc4c179daa2ffa609c7e9048130462ea809b09c10dd65ba820b1c450db67928f2706da0dd45c843159d9a14c418a4c0d85b608cc1ad4187831e061a605c02f028d302671e8b22980f1c7c3f285c4893b2edc285849c980b374c5c74c038fd22e822ffc5ff0a9930064e5823697ff3ba45cb4bfb85161b325fcc2d10965162e037858a97ef06b40d781d6913700c444d4bf59e123c625cec9db17392fce399857e97e304744a94bbb8a5e1b322d8c67d150619bc3c685b083bb07745dd81de97db12cc6fd435386a6023405183510537217414d4beb9a72245c23c4be98966157a5f3c2db0a1f0d3c2874bad8b222eb25f2c56d08710f9e26883e697c7276c19181e9107e217a5f0cbab000a26522ffce051a4e34e45ec8917129617fc2b48df097bf3c5470888051c7a2c8c4a48e0d1c46195c76c8e391dda0a945c68ec10cb60c5676a831496eb37ec70289a31c1a2dd25eecf191361143e1ad8357054e143a5edce3905492f666938d39122e17ca489c07b06b1)))) (q (q (ReplayFast.packedGroup 6 0x2d2c5a285b90b151d762dc8b7f170a043c6238b0910f6115c6588b4b168a162e4ed875d0c1614a430784f1108a2e143fe83df15d615bc4a98ab9023a162a3fec773125d1d765c285850b162ae42b783df125e24d22c5c9db108a27ba087cb4f1612311c5a58b45170a115c5bf8c7b19621ff444d887b141a211422b8b7f02e605dc0878a251656123463e867d0b16276c59b410f859a2834595884508ae2dfc43d810f148e123406d812b172e05cc0bb858b0eba00c463e489b81b22e5a3fecb8508ae31ec22383e31951162e191820103ce0a5c2c5410f908a115c5418a7d14fe036463e8cbb172e00c444d817b113e14b43fe83230f2e32dc08786d4997713cc64c4cb993f6164c4bc43159e2a0c5265bc7fd0f2e177265acb8507ae0f74659c6930eb532662b98c988f2f1e5c3474cb1970a0f5c233844c990f3ae464346d990ae1b62176c00d05da32be03385ae92c31cd44b04cad84ba036409f4cab8e6a2bca654c71107560b6c1cd4acb96522b2a491cb81034e248a653c1ab124522ae12c88aa994b05dc01f84c696bb0d3c3508b5c96ef115c5c244b386d6323a128c9510aaa36fc60282d109660dd46f884e704a22ddc2fe47dd8ba61f72304c9db0a661822651c3250b5919ae3358bb88437205410d47dd900e1f7250bc8070e6a285a650c3fd15e9179e38485e6989f24246274c9f88d6197261ec3f7187932764ed8aa9108a14cc2094c9b8e220e6a3b7c2670edd26ce4ed89b2954b2c645548aa49853189427c8bfa96ab067c5aa46238c5230a43114c9983ae14245aa4a5f93b614cc2094a178fd6297a332caa90cca285c1c74a038e6a280a502c72b1409020604081d8992f1fac2dc83e4991f08b45c9421b8d0e059a10bc21b042e079a646c8171809322e7cf855298ef232c4638a7498eb0a240f4405380a63e42635c1af0bd913262648b9097f729f453f8bfa98cb152c3104c45835a06bc1614727963231122e0c7e30e4e1702132c80704c9197e33b865e987b11bc242418187820e8a0bec17d0302079a2d3c72b0fc6169a61bc90905ee20ba3e9c8e50fa530d650d85d091e72be46328af48b4f170461485a691db28342d146559d9a196432a8ee11dc623cc76c88ed1292265455fce23164508663ce8abf043129d653c8c3514e92f7e0288b8497872ccc61b4ac1929230f23ddc21101fd19d633a86610f7528d60b081e492f7035c3378bb8910314bc318860c8b87170c4bd48398c6e02ca408c59f0da9090e2ce878280a3090c55c838b16fe119c5f98051155621144ed8c8116ea14bc40385b9175a1b343b9c4a112651ab64038bb680a3090c5f98b7f15720e2c02840a386461792028c30308ce2ae439a8aeb15c22bbc48489011222243c5d9893d0ee612442448483100e01441fa843f07ee2ae41e3871114022f0c1ae84fd10c617b435688d280a301444ed8b2b0b1231d2028c5b9093a2f145d686970b3e2e8c28283570146000c02847739572119c4228c3913b631da028c05103cd1ab63418524874f0e9c1dd839e851721dc38f8c6a84872e1455c838b0e6a3f245bf88171b46119c237846108da2cac3b982f71212240462d8911121e3cdc7cf86ad141a168c5a58b4504861164555843b108a22041e3881084872ae41c58b7f0ee628d455c838b16fe1ab450685a30ee6316c48089091f9238144228c6110722d145a58467141a2cac55c8bb31212243c48882f70e6a1f343e787c1048610fc1e38a0106ba2e8c431853f11a6256c2508a7f0515090e04d8259088e30e416582cd0fd2319c120869302a6018c2d785df0a4a00c43418242907338bc237853108ce13bc7bb8f9f1e2a3cdc7c28838946b119c5068ab90b462d145a58911102122065228a7f18c23ae45d984ef1eee3e14702894d04f2002c50083bb1a722dc440380f50c960d742a88ba310c6301429f828b18e637fc4ad8df11c221f3c6fc88051c5e19445ef48399d723b3440b8da3129a09e40058d3901ea15446028dff1c2219244028403181219644a48ed9191a2f6c5608bf88d5b2ae41c58b7f08ce28342d18b4516961dcc22b89110d5a20464ed8845141a2cac40385b9175a2f1c51a89ee8d5b096400d86ad0b1712fc2c5477396562ae41c5873510551c1633e88388af71fa4120438b96fe0e2c2338b8487170e2c2bd870517e515ee1c58bf31211006e00d8019003a20421c5c57b07161c122ebceed0cb50e2e2bd8fc916fe38145c28f9f08de0e2c4978a0d09de322c4e08815191e16f4439457b96fe24245c2846f0af624bc5068c8b0e7a1ce41e989c1102a22042eb89f50a8a1dca64acd271a722f6448b8c90992716f45d64c9196c215a42a646799d7216fc6438b95136e3c7402a867906963de431e89d3131a17c2601c54d0be615a45b0470596fe0e2c5c08249170a119c277846f1f3e38144808c5b141a323c7e48b39185a31b404e815d02a6300c4ed884515562dd429a8704991f3c547bb8e31102e368c4a68db71b7e301413c8dff1c2220146048d3901ea2fe45608bdb1412002c32482fb1d9a3b643298f371f0a323675c85311d823bb432d831487172e041248b8508ae235463d815307162efc1554c838a5e2dd246ac45719051dce3b988d5020a256a641c2491905322e5f9892f03560aaa5efcecd1c0a3ae45ef4773934a16443b98ba29913) (q (ReplayFast.packedGroup 6 0x960128b0b0a862dfc07386e914260fdc4f740258a8607d466585d910f62d3c012859f13ea009c2a288071349009e1bd8b1a804b00942a18b7f199621ec1c9838d0952039c0fa8387141a1ba421f81ff004e2cd405085d9169e201c39a847f00da141c0f340258a8607d443d8393071a0b341628b4f13ea00941bd8b1a804b0d4442e835716fe039c43d8545118a06e437480cb153e1a8421e8353098e177c5cb82b3004a00d401945078df2141a050c361143e02841ac44a9969e24244e484a89997215c3804543872e1a4c03f854299930d3c5af4a7780fe150a3aeca830eba29da330c6611515331e5068b0b0e25083610684d6963b2c1458e4b2f82de009c5974a1990f6184a4c2c98513d2083a026c507009922563498aac850b0f7c142489388b228621bec8e50ac103de09380f6840b22541918893022903fe102817301fd0dde793837706f9331628581e90b2618a2661c72b16162bea430ca2b10c1061601f816a82d305a40c2889e99830eac0328328997f21bc0f44cbd908e2dca65bcc0f113d323e2a583d48af7092c2bd4c7f908e0cba013c16f004e059a036c06d18fb0d9419649778ce22c2c0c545c197022d3c39589770b81280e5a78915124b280c6318924988f1cac5858af6851f0a3c0eb4c37965631fa618c807156616a25fcc6711616290a5f9c7a90e3e1b525adc25d167a2d6a5f8cb0d09622bea5f1ca8912b5184e55584468bc31784309860d00e6278c1944bbb833a03441f94a59849612c40d48a5896fb06a4258807894c71cd432745cd8e7a1732505c9cf10dd27be3928b2b067d159e2b38f04871f0e3c5ed41bf891a29bc0df8981955e2e4a01cc25d0fd600e24b5c68704991cde06d81230e6d25664c081e691cf19c4505479996fe1e641a7480581b619c40a24679961619e23ccc0e30d0119e648a896a88972aac225467582da1a1c26385fd900e239a2d6cb7f08de32922c5c877128d157650984fd147a07b43cc430d9bf2384c4024305860a0c32288c5bd073111e622b80d90d3a2e5a22dc0bb0ce900960bb80250bbd0e3e4a885551b7e30146fd847908b609421bac3ef07da1c42146caab071d053e5c2845718f5030e40387d480a32834028895117f101460618aeb1f92240478a8911121e2e145a7828d058a14c475c8ecd10f6162c02888451eee2c245bf8f371f3e311c5a58b451b46253413c800b102e36dc6df8c051bfe19246fd8e130aba194432c89db113625646f8837504b22c8c4a48ed91dda196c0a78e050a22157c2fe8ec10cf22d8471787cf0f9a1f045d685b7126616b433a80db17c5256642289db10f6226c17b82cb0b1209644ac858913b6211429485e511be0d1c3b3866f16f9256649981f50cce1a4c388838f0ece2aac1a3885f0ac61dc40e485df000a017434e451190461fe45f08b9d02ee00bc55585de829f3ae416582cd058a2de42558e2f1f0a2f6c760814e895713cc54f869281872c2462380c316562bda18ac86b14c5053e7e484ef13b20c52061cb85169e0a3443d858b00a221145848c4716fe2b742558aab087a28f452280db029e030c4038b9d04b21bfc258806f0eae076a255c3ab170a2dfc52385d105e60b2c166895909560bcc1fb849109fa1c441cf8a010a2201fc2f644ab8ade2ae423689ef09562e124f7c5111402096437f839f18ce1c424accb85058a174443d82cb059a27bc2b78bf281870b2c0db80c312b1291e5c2846707d615ba4f7c8450e0e0c8c17983f709fa1c440f7839f14021f4c1a081e9121a151418b812103c91c1e06b8a830eba2432146c58b169e0a3457589ee851b2d3c58480510b162dfc1468497141a0b6c38383c693df2e141d5839d0132025427e848517e527963668bfb0a7e18924efcb8508c2254e2298448851b284c5a78c47161201442c5828d108a2dfc5c2895308ce19041f7841d08922aac51e8a45175e053c5288a4d14aa2bdc48782f712220f1c50083af0a9614fc357816703d2075c40a84f306b9254e0288a1316122d3c623858b125e0bdc1e387079402201c2dc8bad0a2627bc383428d96fe2e1423787a5186e20c424289df0519162e2dc8c4712a6162c49747fd947a29140a783bc8b172c24028858b13b6311c5a58b4515ca2b6c44087fd13b6211443d8a4713b6211429485e50c1618344718323125221ac54d89e50459291e4998bbb13b6238c191866115160e3c54d8895148d2eee451856315562eec06d8123027e201c41e4bbb93b622046188a8a8ffb2dfc5c28bbb1572119c61087fc977727bc2244a4790d618324f2c14b147d19065c283ed092d162e4ed884516962d1406485850b72162c3078ae515b6046c320811d0c8631846268c8e92a7276c4228b0915d6254c2dc858a92a72bac56e8ae700a22c245bf8b4b168a27942dc89db12a62aac5ba8baf0a5e1ff24a9c5d1148e276c4228b8515721c342b7887b059a13f40f7889b12a5291e4ed8c2111021ff24f7c9db108a2aac5ba8bbb148927964228b850932119c1f5887b0ade2aac51e8a45029e2e724a9cc31121a1ff451f88df024217940f2489b91ca27923fec845186224340f4875d825628fa382c8070e0a07a22c5c58517e2183a087c4a103c901465bf875d170a115c2238445080a014465885b9021e115c3868a0d1885043e5bf8b85021e115c6588c471612) (ReplayFast.packedGroup 6 0x1782047c3c117cd020e29983d080eb2cd423f4023811e008c0eb403980722e141f083e3139500e641a823100721f243e687c10b6e2e144d080d10b661a1c0fa8b8508ae2da42b7842716fe0fcc595896b0efa1e14192876d03c900e601c8835046201d44628b85134207d406885b30d0e020c5558c570ade109c5bf83f31656093451a4083846220d403a8b851342175404d803901a216cc34388c503ea14cc3f5887b044a05342d98687118a07d43958b7f07e62cac126808303ca148c0af85ce829b2b1439a84bf00e6078410e8b7f0c5e18c41f98ccd010607943ce842080eb20d403a80cd19ad01d65bb8231106a08940a28cd716f62dfc0a6856e807320d40df8075007106fe1628b848107201c595878480eb026c3f2883507221c7c1c2809d004608c42ea8225095e020c5e4868700ea1624453407580da1c0c03a87650eb223cc10b8b2b100e1e1203ac0d10fca0874319863500e9020e41a809d0d262e1203acbc900ea2f2434381f50012215446289e116fe33341ee8b2b03ca0c9442b81bf12e501d65bb8074807308c404d88350baa089401c808304620e3439a8835044a1ecc5c285b713422db40fa807305260792041c8a700e62b1466b4039897e08c441a8385072201b4381861b0fd62e1446a8b7701b217bc041803903cd186e25f8735013620d443d82310baa08945bf8cd7179203445dd8b2b158a1a1c0f08073100e2eb410e877d07ce186c30c8140895f2c3425788f2914f2b7c5c58b77114d335e04e8693170933562c1821c96d32ae4226431b895a0c6a42cc85914e51db642b876c8e3b246c38e496b96f62da4595896a99a712b416f84d1093d06165bf81770309334639a897c999f0f04378470385b61c0a666cbbb165625ac5e44c7d918a14cc3f5871507a222042be842103c90f9e3ce870a842f0bcc1f3403d83b600f424f42138b32201c59987330259084610b8213042e08445aa421396aa084c0f3488f895a223a035c06b18f9332e625889c931f13e4312810503d11efe12c85050f7e263a2e0c91d123e2e0437685c0947f1b345068a3e99730f5c2b7419791a2065c46c48938766224a65bcb7f0d422e9a3bcc779091932b650089f5073d2b8e4fd82648637133418d41118f0a04443be477f8f0e2b8c3bf4ca5849204fa612c7e9145d182638c87f50b1230943044879941a27ca05cc0b909be21e23e1c6d70f860a0c5c44ca38516201c3e14c97970a0b0c2424ba796fe05bc5d38170879f06a41e749ad8e6a26b2129c25309d91e4658c8791132e2a6411643e993220fa263dca451556112262ec9f510ee2c6a62bcaab15721132275caab09d52d9603c8b6496fb01bc5be4af585be2bd262ac691161612a261ec87b0931291e5558a4691cf2aa44734c35800a1a72609cc4b11412f461248c12979f115c6584b5588c211b45c84b1591ca0d0253dc803089a2ae45374443858a110a0a4c1d70ae62dea06ac17301aa05223ecc8e50fb129de5c282c509351f1e3e687c7095125be4b7823494c72abc58e49a585b601b24bdc41d02cd25be40a8a28847f2e0412587e9047d240e19186cd0cfa29ea477c055110f11ec795411d9972164c08e862890f31a9c295485f8d0e03b43be4849849221222d5c9db162a2a9c3f685aa90072e1423383eb08991afe39587e50d7d1ff65af83590b3e201c1c14009956600222c5c9f50b151c262be821c801327fc00446fd96fe119c47745cf996e228a2aec3c30579132612c88028983130426443a381aa05cc5cb419390f21bf20adc5330fd61852057ca1307ee12441fa848f0e2202bc0ad819310f61a4c0f785d903ca0a041fe87fd15ba018c4134193874621dc1fb83f50e222ab20adc19303da13f41fb83f50e22120c248848f07be284c5958a6302b5064e0f6806309f905061918340815f0fdc1fa871107be120c248848f14262bc457080af03da13f4031815a815f0fdc1fa871107be24cc332885f03ae1a4c016888702820fdc1fa871110be1a4c48480af073905060a0890f12220f7c4228b09090612445098aab051a157406d896e828309640a04113823a044c311415b908a2c2463085450a0216bc2cf8879108a0a0440385cf0f061c2431582b313fe064c0ad811b02062a9c3d48b930f4607720abc5b50f5105060a0844902ae2dfa42fc48f09220fdc1fa871112660a045708af100c6209e2d78683100e14923fecb0912e50e8e1fb83f50e22124424783ab07462e04125823687470e6c2e9839b07462d3c62a42d594020b541d7473784ba1f9411b429d853a372413c894d1b462f3c6e5471b96fe05ec38d410382061ff22bdc09b0af5049609287368f4b1f1442f47a18f8a217a1c7c0bb19450be617c838e8f2f03c44bd46f990ee21ec1cc46d9834229da146c4570519073e0e787968bd732945bf42ed835e0bb22ecca0f0db117363f58cac8b5330f45c245a78b4e2e022cdcc971701150e40785a88a0f31ec5c244a995f6317457a43f1923e17321c9c3e316a90b1e16387a484331e8410c438b95720e2a1c6c90f18690e1e481859a86ef240c5e84353801e0fc2159c9e30bd507fe1bb8f24804b00945c240358c66315a012cb7f072e0b2c1668035059a0b2c2848024806b2e043fb8826804b150c012891503ea332c2ec8b4f10f627b44e789c4804f2c34585806f12e1))) (q (q (ReplayFast.packedGroup 6 0xb8e3f485ec85b30864121cb2d04850af63a08694841b0b8c1b08b5e84070c3460440ad89f62e4422680ad172d08064f18762838b11742318b90809f013c3978b7e81c721bc37440b7989a2cf4440408d81c62dfa027c04f16fe11bc5c2404f813a013a02fc7e10fda2e4a027c04f15562e141628448809f281c4ae8a13041a05bc02787ed0fc22f0463b404f82de280437880b7038a0a9c04680390462089411585d511021ba450989cb00be015c02741f18a520b62027c9e916562fc402740b7838a023450989cb00be015c5958b4f170a0b145ac8449013605bc3db87c10f920a9c42e820d0072280411882250456175405b8b85058a2d6404d803902de28041188225045617541a283a113c60a9c44086e903e20c7402741f18e7e078c0f883e703d2080459740b7857a1bc444086e905b60e8415b80b704062a0c33e8a728407080c39f831d009d080e44084530a1607a43078073022e04340f182030da90716509820d02de28042ea8305166a0d6419a84dd0136201c1ad87b7170a0b141d08b5913c607121adc30506b2089411589e909122cd45098231198601d41ad44dd860a2cd4112822b13d212245098b4f15e626bc0b7435b830a32dc1a7807700e207821acca13045608340b78a0101d6175416d8359100e1ff42cf868702ce152c434862b0c621b3463b41c5968a071446688c7119622f453c8a8309e218ac307810d16f50c1604f8305041a05bc112822b06b6284c5c284fd13d22cac57d88bd115d0d6e5c282c516b10c3e21b84dc8617276c42286e111021d3c0f4430582de280450980390baa1edc0e28b45170a026c162844915560c14378830e860b2e145a782c502de280407582db07420d6c1858304861f2204584884519110c165c28b4f058a11240b78a01074203ac1ad89e31556026c3db822b007208c411285d5060a0c3c44086e916ca0612106c20d170a281c2328484841b28ac5c241ff841a07fa177c2ef0d55195e1d58c9a8ca7194c32b861f1db1070612c8bab005e0702168c95105a11a3e622849a8c5b16744fd862c89871f942c48b190f2d073e47188e1039e130c347478d939e21dc3fc45238f1a148c5bb47f990461fe45bd414190f605025bdc32316ef2f5c4164b1590822a041ee492d913623942978cca8d3f1a4c1e341c19c3224b40e0869e95bf36fc6024acb951231c40f24a9b981206a47174a959572121253aca0d159516be03285ae946b0d6c1aa8a010ded281e1628b84915f22bc63b8a270b9d27a60d58735047926ae43b8c5e93373844713498b952a2a6c5c9497b9d9a14c460b416f92f62e140b78c510baa28ac36d497b970a05bc6288b7f0462175436d875b0dd626824b5c8510d59242e3768a1691f713f462448f385b6332246eca2b03a5144e5c2816f18a228342ea88dd1456144a31cc0c90c7123765bf816f18a2283411885d511ba17bc4d048dd892e144a0dfceb9129206fa30ac5890c2903a60748b7e914f1fb45a289408c73035c5da416f970a05bc5158a13007208ac2ea8b2b100e00ec00485130dc62ae4557863914e61284210867d12b618843568323163a165c42088d318f60b1446c414d9b6e2dfc6d1814c90b3142c30d4853858a333a0dfcf771d9a14c476c8659037d213e39a8afa8f8f2c3403783288f7b105c4bd47b9886a2e4c5808afe8c73284c343841d14e507460e8863917f51ece40386248edb13344cd476581b6262c6318a4082df05bc5bf473f941a21041448b6301b62b0a398cb3509a22bea071c0e302e62e9a37ec47f176d05be5c2823104561bf43ad846713421134074c0e902dd1bf62ea88070dc62834595823104561b6c5398ab912722da4343816f13411b8e54086e282df05bc09785b287e7039c1f9812f02dd1ba6663862f0c351b8e5418bb68db7283428946778a7e2c5230dc7e519a9063e0c785ce81d7175439a8b2d01d608ac571854b16fe201c2ce885f02ce119c5c2447f9082173a075ca0d0c3611fc5968735045617544be868701d6214c53a842115c5186e54080ea895f03f446d447f88fe03ae075894a88ff2cb442780ef01ba08ac2ea8ae30a962e141b8890d141a2a042574213941a30820e9cb8508ca074a0eacb85058a126a0e9c2c5090904ae403859d025903ae5c280eb04561754571854b0a8a074c39888fb0002272c371867d0255074e2ce8807166604b2095ca8304262ccc36d885903c903ae09580eb0072074c42d8a83046208ac2ea822518c62c145808b2905fe29cc55c8b690d0e11fc0b787bd0f720752095c12b01d7074c118822b16fe1d6c5c286fd08ce113404e8693025e03aa095c03903a62a0c06f80d71652283448682ff0256315c48545ef81ce1ba20e9cb8503a60fd41fb89ca895f29e4343842084a3152c34389aa83a72e14509822b0baa12bc3e08b45169628ac0e9404f809e2cbc0f041d5955619dc0958a41025e2b0c41d80730e3a16dc0f241d3965227ec23f873b03aa074c12888dd0d0e10841ea44af970a284c11585d5145612bc5828b01100e11fa257c7c70952281c2db873f079911fe59489fb10b6002439d89e504a229cc557868710d610843a444278c6a27a431344218a962ae40b343dd948a30bc520439194262b2a149caab0e2509464fd89e505fd085e2a58624837f3bb4615414d902e0942068c6310a5e) (ReplayFast.packedGroup 6 0x200c223844d18722da453d8c85092a1a4c2308bdf18d2218c42e88e5012a211c1598cad06a20e9c59b83ad04ae1302056c1f50716141c577890918b6244448782f7016e02b45bf40b7970a0e2c004880709a216e45778aeb18b60bdc0d18ac709da16ac09280b7077a2eb4090412595d60e2c4888aef01761a0c5bf85ab108a00242dc850718b6200c01a849302421b342418c39044504861c580090b722b845778aeb18b6049406e831702422432092c4ed064616ac4ed850b0b4207a43a2888100e624a43f0812515162f046194035908a31844ed85850dc228b401a85350ae22d6c4f582ec816f276c555840916ea2ebc27880b70a5e23844f585e903d102b65c28ac7001213cc4228693015e1a7c63084470c2610541dd83c308b2102459d84a514fe0ad405680070a591fbe252821f03c10e2e5c28b81071607d43f789a116711fbe1c58b7f0fde141c577844717020a3406d89db16ea14d412481a90556051c0a984848fdf07d45c083f513962ce21c5c38b17090ee65c0824907710e2e3f789330a0e16d4636844d07151fbe15d8b7e8b6b2aac4228c808a0f16d4332850715d6244448786ed142d141e5c08507167116d62da887b136516d65778911121e16d437686bd170a0a3463684468b6b24cc48785b48c8705744af45b58a8a145c0c9450783ea272c5c284570a0d0fa631a83e889cf139c64842ed91c2190c2da418987ae1ea40c4401380260bb23d4c13d05fd17763d485dc8fdb0edc5c98aaf11b51f1655c85d08f7b01bc25881ad12e11ed61798830856b02bc1798ac7082a0ad4252817915222dd45cb41178a4a17b2086c10d022e1e0a3c3c32318262dea3b9c36112fd1db644f889d108e25b23b1c85714f51d06633856e8e7b185c4c347178f6a0142385c38d03c913a61db84e911b51b963f785dc8d571fcc2ee46618646073c38541d183a210da239c901165a11ca0a8c13d02a21e1a307c3c1057d180601c85d507c917c678a88208ba3115c2b745c99e0a185c443457f9616283466381e9189626fa0b2ca0f02ca058c2e8456d85f606fa257c4af11a114ee5c085b90fa1045629981148a031c7c40386d68997205c5bf442d96a610ca205c877123a17621fdc46719710fe625883bd87d6127a1c2cbff0ada187c300437f970a2dfc43d8379892211bc2424331970a1c5a197c91b12490c0639e857e856b231433281e485370b2c349871100ca140214ccb33167d088e4ed889a81e729f4111406185320b14152887b06460d0414d829906020b146288ab9054a21ec5bf83230682152c15a806110f617640f780f301f2079436684a080c32cac030887b058a14fc1a0406183d21e6c4868005050e2aac343836716d201840b6429b8602019c191887b05362b5c5708a0d0602314455c8b7f0a960c8c07980f903d21b344868005050e210425087730d0e0d9c1e6833102da291462b869d0912120c03d835706fe0cb214dc29b0a7e3144191887b03d21e6c1438c5706ce120c330406189061a74030866085eb315c52242b590f617640f78323053603cc07c81e50d9a128214dc9db05e90a661bc82c5054a21ec191834105360a62151cb29188d0a6e162887b0a7e0d0214cca0d18a22abc559832310f607a4143884105322c241c6892b1322265c49d83bd0f8a20fc55380f3172632843f0805085330b141918c5103d20a1c1b38841000a1b3400982cd05ca283455c8b7f0a960b2c43d8b2b09422434343816d0d3a01841c283f910f60a8c15a829905360cac1978b0d13c60dfc61b88a101e60f3448943f987f60fe462b85ce870b115c5b4840508020caa198c32318a207a4143836710f60f7c2568b6918ae102c41689e306610de65c0801313420b2c1668a6486ab2aa43cd42a590f60b141918341054a14fc0f442a5854a0f5c43d82c501ba1b7c22b8b6885d3019c26542a590f60b14191860f06820b341bc842d10f60b14191860f0be20de4545838506820ba4152853b01e607a436f82f5108221442e4893706ce1aaa152c87b058a0c8c1a085f10c1e0de41aa885b054a236a216c9fd18d2315c144853f03d10e165338a6b11b50bd6609842a854b152c29f82f514d2216c5458b0d16fe0c8c43d81e9054a001442082890b92255c4b285d918ae10b43de869d102a0f4c3be806d070a1b62355cb0d00ce1986196832b13c6211c450435586f221ec16283230c1e17c45bf83410a960bd429f8c6903d2314400282890c22315c20d8419085a0d5434e4611908217241b3437990f60b14191834106f22324634437990f60b1419183410a7e0b1443d832311b617c40f488410b9207a400288410c2221ec16283230c1e2dfc1a0854b08ce2d8c555844d085a1a7416689fd0832106c1f7836705ca0d541668b7f08ce21ec162860f10822d8c555844d13fa0d042a583ef0f7a200c5538a67155e2acc534898905960de42cf89550ad611cc5c04379902a0de418a82ba86f31df41bc89c113962e021aac07b06a9184643d8323146e28c42e7460f94c2296c46d45f194aa293446d44ed950619821d4cf771ef217c212dc4bd04b60ea427644dd96123182231c04f0301117e50089f507410f3e1f583ce88bb0fdc5d042dd85960b721e7c1a906890d6e436861086b3199c372434585be1db219ac45f12a50c760eb82c3005a2742182c3cf1701)) (q (ReplayFast.packedGroup 6 0x25023cbc5c7169e02f2393c8450e4d1ad645888cf0d6916a662985a885db3b04176479397da309a3bbcb5901c5047e55486710fca2d145858a0d198e047c5fc477591520c3a176c5570f8d016e16d805a823f147408f82ed086d1cf641d8a408da72e1464d83e3088d06c65c283df0e7a098202dc8a50da6016c0d886928ec719c45858aa90f2e1e6c0778bb88e7b06dc66945a3864a168a38dcc570dbd1c263bb877514e109865c283df106503ee07d80f904c11ad67718ecd15811ac63378a8a8c7f2834661461b81ae037c30ac0f10afd1846718804f1c5d17a64e7837b1355172643a863e817b245405e45b583ae22aa266ca0d099a23b2178c2f1006a2bfa2d4c8eb0b69082e1058b3089c337c439444af8b9201521e5c06f0f250e8e22b83a287371f943844357815e37c41864353970a11bc242428d970a0b142d442618fca18520b1ca331472228a0afc4570746223a0a1cb4f0bd1039e5558cb0819f17541cd40bd939e098203dc4f10c35016614682f715e2058c0af8aeb00b201ec47280d710ae000405e80c70a7e2e6c1a08aaf019e272c1a940cf97021cf42dc880709c21ac435a83cb0a5e18c44d3871b0ac101ee02c80e716fe0a3402c82f702c6057c56b80c7017a0f345958a1b10ae033c55c86cd1656286c42b807b0cfa29cc1f582f480f70c8c0f480050c2201ec55485ce80f70bd424483df151631ec06d8693087a01845008357008e01ec159869d0ac6050a1a9c2b31135039e00080e71702272c59c40e78b2203bc06f85b9170d033e4818b9a80b3039c60a84af01ce0fdc146816302be016442b88d718ae173a02cc8df115a2dfc007828d15e2057c56b8a1b00021d8c0dd83f71656033c06f859100b216f44348b87102a0aaa067c6cd019e0d4a3b1cb2b170216e44038bad07f22e8a257cb7f07ee0a340b1815f10ae239425788e507ee058c0af8b2b143603e444f8aab0ec61a1c5de44af91ae315c2e74161901223fa073c3f7051a058c0af885701ce239425788d918ae1ff2073c28d16fe2bc4595816110461a1c0738111102a201c616482387ee2ef23fec0f9113d01665de868701ce016411a81108b670444486416187ee0a340af8ad714361b340b082f58f8a0bd21a9c1bb06a616cc343890c846b2054403823482c3003c1468b2b00020fe41fb81610d0e2ef239ecb810b721f4211cc76f0471172639e85c8810b201c5464081810a020231fc83b0c7d14362dc850c8fe73e4454e8f928fdf3c544db47e78bae187c2c247c7987616d430fc61f1da90b86124824080ff01fc1708cae8f732b4c5bf47a5858a11bc228478f89a20bcc1ab475d970a1a4c24c4755970a1a4c41a4743805e079a3a0cb81047a2efc11c45cd88ae173239cc8c11166228a252c4a516ce36dc16846ef84961bba399c0b30b7218dc5c14731908225d2394cc2716621484383c20b0bdd1a6e1d5869a8e0b34e448b83068dc3205c60246958782007415388f28cc70eac4f188548cb7279c4e389c486d70dac21a8afa8ca7205c5f44647897e2a5a047c17702e6023a266cb09006a25ca1fcc2df099a2fdc1fc45ef9c0a2fa220bc613082e2d622f4cb810ba613622edce0d157d03d607a8b671b6e30fa2ecc09509f9132e5f684ca824b191c09245d1941a1ee2291c78f0a450ae605b82b88b6b3bbc5c745a19dde2e522c2ceef0cb515c67768b948abf2824329455794123b6a2aac9490ca515464a48eda8a5b389459145219c4a2f6a14ec29d1bf9002e14e800a84f309e46fe451384f237fa283c2790015012e025855689db012c2af44c1809637ea252c9510aa1124e4a8855481eb03d42a843f387e62dfa14dc2db05350626509818888b71ce422d42ed93ae0bb2230c5d117091056162895c881328442764335866a2e121fdc7e716fd083648a820c877b0fec5c243ad8e862e121c7cacd17090e2e58487c686370b7c18d425f962e176a05dc25f112502e605d80b887071ce41c7430192220c021bcc8150b3e18aa18bc5970e661a5216ac19f0bdd0ad655c82d4851b21d42ec426190ee23d212bca0d186d095650689ee840727d4289414b92361d52092c64904062c8205bc0f50aa902be7028569133502b638f80bf0d4a198c1c7403d941a1cc201ac0ad12660e2c2dc850715c22bbc5788aeb1212316c48882f7170a00f42da8b7f100600d446980af088e2da41658187016e21143ae82590dfe1d043498711100e31ac2cf849c824305e45cb40b7970a0bdc488890918b62bac5788aef15c2141c1c580ad12662dfc2da8035015e1134230844704c22e1416582590dfe1ca406c82550e82130438883a6806b2e14401803d0b7200d41ef87c51872061c4ed8529145a2b1c42282230e0900d640180090b72234c4ed85ab0a5200d44228223107e1c1c0f4403d970a07b42dc82c508861ed45bf8acd08de0de4224848516b2170c146848309122ebc18580db04ba00f2056c2f7120224245758af115de2b84283838b015a02dc403868302221e145c280bb0b72316c5bf81211006125434b8125170a03641ef8c3913b60c8c42287a4824b049424886ff088d04861468aab08ae052c5d789db190607a205bc8070d060e0c2cf8785170a07d405d85b904c62dfc05b828d08b2114c06d81231822148427083a7035221243f7876e816f2e1405787b50222) (ReplayFast.packedGroup 6 0x18aa239c59f08320d42175c2eb15e911064888580881f1a540f3440190422ad21d8ce1b0f3a386219ec33d06b10c261d5806f12420c221acc2bf012a1a7a1a6c40508023302151ca0d05450cbe3958a74861301bc63f88e685f714c461d42f581c232c2148c69108e50a2e395832f18a9097e5c2846707ae1182107cb2b0c7d06462428b59088a284c58a415b9d7230042ac85a082af0f6c434412980aa321c3f741278fde0152090cf0508f60c2207ec9cd04bd03e607e80f91131047e4df86cd06461c4c17a8a19171103ee207812081ef0b1441f85d9030103c6555880281ab2c64422874f139223f43a3858710e1033616686ae815318ec31340a781ae03c433540a580162e1424c82cd05960fe2005c5b90015025e5948ad88017002c3f28097071a151418080a500a2168a04bc807014e2e1400589db01f61f9460a850101522a9442284c303d20c8c42882871322265c066800b014e02a44ed80fb0a021b3404b88d306010336443882316f6158c1628aab15462a9c2ef86df02f62acc43585dd0fd902a600589db182a029c28088070e3e2e1407d8ad307be09843e2887b0dbe20a2053c00b100e1f94395838d0a8a305405280510b8a05bc57e40a58e56002c4ed858902b6186428c80ad03c9025e5088358801716e429880f70e563f2423d8f051f0a201c5c28f9f05b614fc0048129012e3ddc2778b0b141a029404b8129102e36dc005853f182a15143f28807170a03dc39582db1f3e3f2423d8f051a7202dc6df8c050a2619240538c150fca201c395844102de2bf2053cf371062016c71785c509ea029c004872b023e1aec36186330dca1b9c66340a79b4630fc5f686d11812233417d8f15037d02964148501165627bc29c8ba3186e07a479b8831168a21b43988ecd1e2a3ae433d409782520eac07b80090a7e30543f28807170a1cac16d854b15a6115c0a780a5014e1cac5c284570fca053c1d582db012e1b4c1668cba814f20a42808127165607a419186d3000a214443d82cd0d6e1f0c443834d0f8a15e433a8a130ae61e14539859f076216bc3c5820f0452231c25b40a585b602a405280a70e22248406a80cd133e0d3a04bc441004a025c5bc4129902e36dc005853f0a8a2e1407b8f9f1f9211ec78284931b7e3014289864909ee368c1688bed0da204a43748b0b141a312c4df86b503d21b3454586670bd2232479b8f15032203dc2a28129141a2c2c29f86e9189626fc35a86cd1516199c4648f150bd23cdc7bb8d270926205c6db8dbf180a144c27b8da305a22fb4368800b0c92305448b8b851f3e3f2423d8f0502ae05bc7178c0905f634e417c855f08d6197431e878913a63cbc78e8eb905d9064670288af1c1a0b1442a856c82af3cdc23d889b1d7219440df8c0915fa38ba094c807170a1cac2f885011052305436c41278a021cac41483230a7e07a45958009182a15143f289cf169e17a4148828b0252049c2508aaf0a8217f43c28191160e18640ab45f1900e1f9407b872b15a63b346938493102e36dc6df8c050a2613dc6d182d117da1b4400586490a7e30542a289171f3e14c47e4847b1e0a224c0b786011c5e11046048f3705f619642358d3905f2314c61d86691d723b0476a8bff1e123c7c2f84893900e1f9407b872b15a63b346938493102e36dc6df8c050a2613dc6d182d117da1b4400586490a7e30542a289171f3e14c47e4847b1e0a224c79b8eb90ca219642358d3917d621545a08c3b0cd22bf471784f505f23b0476a8bff1e123c7c2f8cf2f13a60c4c34680550be22336594873b1192049c4864893900e1f943958afd088113de4038b850e5613dc280853f1052232c60a86d991261b6a27bc8070fca2e1429f88cb182a13dc30086bb175a1b6c2d8889289ef201c3f28b850e5614fc465853305b62aa41c986d915fa1a4c27a818d076a104c2be84f69193283446448cb95521ba2464c3cd0545136e46984db03c9231e5a285c491370f0444d48b396561f0a44dc2c508e103de2dc80f68af3152c343816c81ef03dc5c28c150a7e14042bc832303d221044598a0d127a22bc44d82cd09fa0182457c8af127922ce29f80f70a0215e419181e910a230545c283df15a61f1446d8457187122be58a8aab0e1915e640380f70e3e20a227bc83b0dd913461d58711058a060207bc72b01ee284c62440f7961614fc60a8b8509a21f9427b880718920fd41fb8c410b8a13d456e8aeb01ee07bc2bc8693052615fc386821289a32e1427b84d10a9611bc1628853098e023c5ac86791562038a27bcb85034613da456c1e9161626fa454c9cf040122867cf883f037d226e45f8c570b9d185606b86148dc336fc37047a98f5229ea449cab90f8a11141f180610d2521b642d829f0b72237c1438c2113122554557886c911f21ec0c6841290b328045a946b581de216233dce050ad236dc005864b102e368c13d894d0a2602bc328865908d6197431e867b131a274c7978f1d0d6a2afc7068bed1a7230fa443cab908de236a411cb5916f51dc655c8ba28a3b1dc441140f78a8a14fc02c8b0b15ba03dc0f2890d02461b9c28e486d90d62e0a434c37b1616082242ec26b01d6090233cc72b169e19e242ac569157d0a16162828482cb2aac22b81650e4d20fe16283529067211c2e748238a3a07a2404cbff0b411ff63f28b45160e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc614898315160d7c1b184fb100901f600383ab058e03dc5c2401b96161cac5068b4f170a001c2e986a303620bac0b0803d01ce006c31f8349164a01f44fa8877076e002c1a0407d88ae0e8c237807d0bd6079c287877307920efc25a84bb01f5006e22b82df095a1dcc1d5801b0d6e2e942ef41b18ba62d3c2c5416182c20b74003806f07560b6c13b82f516962d140d8825f04ed06c62dc87e3155219c4585880707ca06c42cb8b83161614045068bfb14850bd63388b0b0fa2169c2e581b101c20ef2174ceb91d9a14c456042dd851e058213ac2db03a60f041628375111905862b48e051b462534283864b102e1cac0038e2f170a3c5475c840304ea3c1423d82dd1eee201c280882916d60ba479b82db1a7220c407a8ecd0a261964057846b181219745a0863d18763c7479789d3131a0bd4174872b100e20a42808b85000e0b6c13b83eb187a058416582cd07f10bd67e48f9f07520154410897b1d82268c5f68c3f1b6d0ba63958807105214045c28a0d161609dc233820913de0fac24289af05490b7612f827684eb2cac5c282770e56001c5878bcf141a1334627884516962d144df84dd05ba0b6c3ab844110620c8c1c6827485bb1eb4028427784ee02b4280880705ba002446282e9000e2e1413b828f0fc6050c16d83ab0e56201c4148b2b0506115c0a786d310f62aa42dc84f50d82227c423869a85d32c2c50686711552083c5458cc711162d1453e853f0b96165c27b42dd970a09dc3f1872b100e001c2dc87d109ea2d3c57587b500b21bb42cb8c59062d0a3e0568441118a1c2a13bc2dd09de3e141478f3704ee11ec78a8f050a021cac403882916d6001c5c282db10623b3475c8e2f1b46253469c80f50a2602bc6048b4118763c7479789d31eee26347c48f970ad23814283864b08061964235865d06261a1440b8f9f0aa612041548be50a8e3e547c38f7900aa20844bd8ec113462fb461f8db685bb09dc0038b8505b60eac40c869b052e11e2147cb4f094d09de26687e500a109d6139857503ca234c54485450a6e0d041f28c1f13d61f7c3c88b9284e71ec4028419b93ea19da0b8cab908de328a0b4cb59148105861e3893910c5057e760897a81fb152c1b8401b8036057a073cb4701f9029e19b828e800f001c0b08171033609cc2dc8b8508ce0f5c0e98445081e0e6c43d82cd0c622e1429981ef01ce0b742be87e501822b4456d80a7064607a40b48b9b193229a412642738b720e6c31888ca833705841398161170a001c30482db0b72119c3f2880707ca1bb422280e710f6066a139cb0b0ce206c4403859a83632aa435286a71115066e29987e51076023417a831f00e61d8a0b8c5b90fca13620b0cb850b72001c233880704be103c0b08b5902e2280431c8cc682e32e14003816108ce2d6412f82db0b722d4c0714161894e1f9402885191e6e001c12f8b85058a38bc69c82cb059a3e7c7bb847b1e2a3ae469384931b461294289891709821b446048ecd168214c47828c3b1e3a3cbc4e9898d0a0e192420185550bae197431e8b85102e0fe47e483a900aa20844bd8ec11b6e0be2046c9e310ea1cb2022c43707b9010e2dc87e50e32014201bc2db078216b4046850e800f002c39587e5000e00dc1078a0d16162d2c5a28043015a14cc473867115521cc441d8a8b176214744a284f107360d6c37681e5110a1d32021c007006e3e7c2778f771f9214e423d8f050ad23ae47c285191e6e124c2838e2f1e2a368c40b84a50a2616e420780330c2a2dac766827717da0b446db4037800e3f2429c85190fca38bc01b85b9100e36dc1f2847b1e2a3c145c28ad30a623b3475c8d270926141c6df8c8d0a261924201865908d619742dc8f9f081e245c05682db1e6e205c22b86c30d7634e41838bed0da230245a08a0d0b6230ec63e83231e3a278c79789d306261a3402a882117fe3b5476089a30726010c43d869310660ba2021c3a10e1a28046218c68806f001c7e4853908f63c1475c85191e6e349c24985071c5e3c546d18817094a144c3248403122e3e7c5698ecd0a621964235865d1a7213043688c09168230ec78e8f2f13a60c4c346805510422ffc76a8ec105f236da003c00b0b7205840038a0d161600dc056853311ce19c4554883b15161ff4278839b06b61bb444588850a5500de00384ef1eee16e429c847b1e0a3ae47c285191e6e349c24985071c5e3c546d18817094a144c3248403122e103c30a8f9f16d600cc766865908d636dc32e82d10c7a2fb434286d11a72302417c8ec1011e3b5478e8bff1e5e20846114033970a11bc16288530eed001e2dc8b850fca001c26c880715d60f94569872300b21bb2003c4ad170a0f7c2dc82db1656002c39587e508ae0a143e28c3904c211840d882cd08da1364207880700122d1441488b3050631a4001852f10de18c45cd89eb13c608742b085e110ce05ec4198b5d06ce066c019851f006e1e1402282750d0e294c02184b302e2001c13941619696058229cc7e50b721c6426680508a33171c3f28b4f09b1103e2dc80df0d690bee78a82fa86cb196c3518b928697368c40b8bd885f70d2c0b98f1c840b3c5432e847a82e715c430f85a0811f3b3462982fa80fb01f41b2898280eb16e435f406b87560b6c047817702e601d4035840e827b235c53c8a6f027a081227bcbf3169a) (q (ReplayFast.packedGroup 6 0x201c4628829050600cc33189e30afa21bc26d4033873a32b40cd4025804601d45c283df14262d3c012896080472e1400380fb020a00cc02d82db0b7201d4509840f02e205bc50081b11b4625342838b85000e03ec019805b1a4e129428986491d72245c0b88d3909821b44328809d044a047c0828f3700ba3f242dc881708f601d478a843d00463e7c02b87fb1e0a06fc42a8db717d506c65a9886f115e15fa0b8c00715fa00ca08fc04f11350416003803300722bf2019c0fb05b62e14003872b0a02201c41480330ea222944188a0110f60c8c0058340806703ec79b805d1f9216e440b8da308f600cc005872b100e20a428080fb05b62e14003805d0b7201d401c8bfd11360c8c107810510f60d0415984070f0e14d46524033841e3e7c4a68d27094a144c0578e050a0e15a43258f151d7200cc32880431e0a06fc55f8e0d059e2fb2082c58f088a28044b582b481f701745a7820e80bb01d45098b85000e123c1fb83df07ea1244052805d02c2272c07d8699114a05c43a840fb80ba1f945c2800702c2016403a83f707ea272c1ef80a5091e16e42078615064603ec500844f05661be434988810f0e07bc3668529021d03ee36d86ad06822ae443d819080bb03ec395800700ea2e141fa83f709fe124434c880710520f7c5858209123e1404595824f0482029424784830b72284c07381b1063a01741368065104e179c08f859f06f221a426f89f713ce149c5f9810515461db20d8c9f510ee0d0446f898e81f7001c07d820315f903ee2dc872b100e20a42808075170a0f7c5858a1301f6282c4e78cc70d9a2d64545887b0cce21a4294878682e321ec500850102e1066e43d834082e30d0433b8b0b02af1b343588322823f1b343898a8b0526312c4028c35115903ee4e783df142610fc4578877125a07a2062cb4f0fc61f74353815680eb031403a8aa9141a2fe453f8a7d12ee2c2c5d885b90a66031455487fd16161cac33887e30a3a239407d410b815a055c0f282bf14022a244038c7081f719fc35640e995561132062c007018a09ac074883f170903a636781ba818b03ec0038b850b7201d416d819b018a026c074887b0f3d03a604d88070a021cac0d887d3057d031603a85010c2a201c50685b9018a21ec50c80e3162a2f1437840c59b46253469c80f50a2602bc2b48e05122e349c2608e0d157e2e1400380750b7203ec39582db0336141c3258eb90ca2140430a8807141a2c2c79b8f150216280408f89db05661bc478289a108f606c406e8003093a167c0628007170a16e403a850101f60b6c0cd8f371eee18545b58da3129a141c70285690c963ae469c80f50a2602bc3288ecd0cb2245c69384c11c1a2afc5a085d71e2a2c2c506811f13b611ec32e863d09de3c141748f1d1e5e274c4c686890216280437882b3134208ac60a81711f3e36dc1a588431d8225ec41080551ef23e2c7cb855309020aa45f285471f2a3e1c7c2846701d2200a062c2311f9222840628a148377283458585b900ea103c30a81bb14322c54071850b110a0e6c63941bb80ea103c30a8a0d1616001c5c285b90216047c50086f105b60acc16a89a083632cac3e18c57198d047e4968b7b1896047a0cdc04f09d620c410080e282e30584403850105e61c7c11881bb037a1a4c1cc8939089e1f4c43188d10f861b343378acf14ba2a2a0b0c04f088503ee00380fb13ea05bc57e410b8cee103c37486150e3503ee3958b8510ee01d42808b2b02e2113407d8b85000e01d42dc850109d6331c20a8a0a81f72aac0cd8cc680eb001c07d826b00ea1b3a07dcb85000e03ec22b8b6916561c7c03a80391872042c595871f1945042e15f87d3100e1f0a07dc075000e10545c2407d8b8e27d436d4075800e01d401c8afc80eb2e1403a8457088d01d65c282c510f61c7c16d800700722cac3e2840f100e20a43e18c69056624b2035c009169e1cac117899311c2238c2f48633143a0daa01ec45509760ecc1294025969e171c395891f123a201c387401b84e21572003c2db004a001c5c28b4f0036058401e83ef07da12ac32b403d970a006c00381610956125a012c00707560b6c5c2801b04ea009401e8b85000e006c0b084ab092d00f61f583750c7e32b45358a67075d00965c2801b02c201d407e401b8b7200f416d8a0d0036001c184836701ee05845548671161623140048b8500fa00f40b0800700360b6c50683ab00de2e14070806b169e1704012844707be27ca03eca8b176229f453f807d0e562d3c11785c110ee0d9203ec07d015a095c5c3810b111503de42888df050d01ae1d582db09e60e4c4938693052a195a01ec01b1552211452f401b9d7205840038e2f170a3c546d18817129a141c00d8f9f007a01ac69c80f50a26192420180f7187e36da07bcf3708f63c1416d883117da1b4460481bf1f9201f62798c4907ea0fdc388889480d7129c3f28050807b2e140b08007029e22ac65d401b8e562d3c2e986a301ce006c00489f510ee01ac00d803c80d719dc035887713ea00240738a0d16162d3c39588790c7e0d241db83410a8a0dec3338a8b14fa292452784e880d72c2c052834111c2237c47183b7068e1ae42bf8435022608b201ecb8508de2c2c3958a0d169e001c2e981b105d6058401e80e700d601f443c863f135e2c9401b84c7102a09a4138854b04c6) (ReplayFast.packedGroup 6 0x220c7cb85530cd226c431e8f7902be3e1c158420188ea0802054ca7f14fa02a44f2420184de2dba054c591015106ee7bb81ba83df14c42b841d58c0e05920e9c669171a066a0e8c81715bd019640b8064837f1a2c0ca417181f605c20bfc63d05d21a143d380fb13a6220c0bf41bb8376154a0dec0e7055106ee7cb81b79ef2050a0d9cecd0a62196202bceb900ad06c67cb816e833718f44e981978d0a220c0cac0fb02ff3e5c0b8c2a902df154c07341659e560bf20afc4690d11055e2348f8a82a326343444143931a3e2a0a0cf1f1e61044e78e86728217141c32541058a0e192207dcfc90ab5039e7e4861c81cb01cc2d240e397de0cf206ac6ed04e5006e269801a80d701ac5c040cf907e2e12063c0c708b503360a18b80818b23e45c2404b80fe012a05cc45904b502b60d6845c814b02fc1c1407f894a130203ac8070b720092019c0331709019615c8c04807b11ac334403b9d72057a019c00700660194003807f006600f4509803b108a2c64162846f16b228f433383771562137c06a40658e56276201ec3df0e56276201dc033000e00ec39589d88077001c019837700fe00ec1f5800b10b6019402e870d02ca07b427984fc8067001c01e8033058a01d403f83f507ee0b9c01e84d1006501d6151867905ee20ba01ec3ab00fe001c1ef83ff07c20a8c33c82f7007a0b34369403380fe001c05680330a96002c052832f019a0fbc1ba894e8067001c05683ab0172001c056885b00ba2ae403f8b590756284c1fa83f705ce01d432b80e70aee00cc1ee8847079502e615182f700ea2b8a056c00713f601fc01d8065001602942a288070b72232439d8b0b08120a92032c9fb10f619dc42d8a1300ba0d040cb8ab311c2237c056887b0682238433b82cb059a284c1fb81b709fa1c44136859f0c4621f4032862f02ad02b63958b0b165215fc254859302262d14311834703a2193431d403393f62a0c01986b880ff20fc003885b0172001c594887b00fe001c4fd887b10b62c2c01d80a50b7206dc02e81b90682118462b8b6911be2ec44c7881507e60a6a03fc63f168a02b42dc800713f619dc42d8b29018a002c40384670e7601fa062c677001228345858341032e23841a381570d7213e408987ff096502e649c805d092e002a056c00710b62f3c3e2800b00b901fe0748cc680eb174c067406b9696203c2e2405d93f60eba02dc9fb11b100f61a685728077016c003803b058a201c01e80070076017450181d4807b002c107803d00d500ee02d871f000e2ccc10780a513f600ec5718501025617540a08aac80b7001c40389fb00ea001c4fd82db16661c7c095850100b6119c152879f06ea121203ac00b07a901ae1d582e7155a0e842ea827e80cb2c4c58b87ec80bb0b14233871f000e01741f581d280bb2cb4585848506ea284c4b18af680b726d40038a03014a00ea02bcec112f63c2202ac5d3100e1632021c9cf16f500f64f8803b8ba60992019c1950a36164c31140258a7e18c431640239c0a15a42ed4007970a001c03a8023004a00cc04d83d707da0fbc50988e7108a00ec1eb83eb14262c2c3388a8b0e56294419f403b857e0b6c1848ca9067615ac349403380ea2e140118025000e201c2dc83d70ce21f8c3958b0b1426239c5548841107600cc51582db118a00ec2dc857d073618c45dc403b8dda222c22d851d178a21bc4f1839e80671cac5a783730afa1c3a012c007170a00cc0128023013616e403a83d707da0fbc15f8ca91402201c01d86150549009600380331232008c0038b8500ea0fac3958b4f0d92284c1eb8b0b067e2c7c5938807006626e44d789cf01ce0bdc04d85b907de119c0128229007a152c2a280cd0bd227f433385ed1516167c18a81511526127201ec5e710fa256c34984770bea2d6444e40338ad22e1403a802307d6015c7cf80070f820f5c7bb80331e6e11ec78a8a2b023e14c47668da3129a141c69384a50a26192448b8d3909821b4475c86510cb2205c1f783ed007a21545a085d70cba18f420782db0b723f2420d841900863c141748f1d1e5e274c4c683a900aa20844bd8ec11086017413580fd00b5017648b8e050be636da02dc05b146a278c1b3886f01ee15fa02bc075170a008c1f5820e807b368c25284c11c1a31047024033970a01d401183eb14262c2c4f74025970a001c011807514560fac3958b4f0d920bdc509836907ae0fb423380e517a20b840f682cd0056072c0e685e916b20d3c65e832a804701d45098b85000e008c012800b0066008c06240338066026c473883b118a042a019c11f0ce22c2c2dc88cb11ce103c5548a8b0ffa14cc0718615064629f453f88850cfe0d02012c0250066001c01c86ee80672e140038025007a01d41f183e10072008c3958b2b0066008c0568075170a0f7c3f18a13169e258448f891d12ce1bb44d64033823e32a415f82db075621ec21f869314020f0c33b8065100e0a3c60f842311be05fc19d80330b5e152c114816a804b2e1403a83e307c22ff4003803900461cac509800b004a1ee402b82db118a016c33189e300e615f421981b30d260e643868a01075e214442b850b03ca1bb432f405b873a0b3434987f700fd015e0118075170a0f7c00587b913ea171c43b80b900d60d02012c00b000e00e4011872b170a2cac0568025023e0b6c29985010b72))) (q (ReplayFast.packedGroup 6 0x2dea020cb85016201045bf8817015a3c147cf8df108f6033c75c8d27092637c413c86d105e219447028e0d0caa11ac1a38d3916fe0f7c7bb83f71426245c2778f8500b2019c78a865d1b6e0ae41b482a705d21e9c0308d39122e349c421814d07620f6c462881d02c1018616b803b0d0a3c2478c831111063e5c405836b1ef226c40b28f370c0e27d403e831f01be321c6d186930a9e0ec4030411995062e7a06fcb2b068e21dc4fa807d0cee2ae44868b590cfa010a033c735068e201c2dc89fb10e62b8c3ea8865117e22c42a2884102ba2a9c2e74041970a214c23d82c51c0a02b41ef8f7705ce12c478280b10b72245c7cf84ef1f0a3ae469384931be20bc413c8b2b16fe36dc40b846f03a22d642248df9061a38343288d3905720da4153855508d6010478a865d00ce3c1475c8d27092637c41788279016202b45c2885309122dfc6db81d1061a19446fc881705720a9c2aa846b08f60b9c59582c508de2d6422480411e2a197469c89df0e6a201c70283df1eee245c7cf84ef1f0a0f9c08c8da3029a3b0417687a705ae1a1406f83c1058a02e41738e2f0c22118c424820104ce0e9427d8bcd043e204206fcc9518023c2478c831111063e5c405836b1ef226c40b28f3701be181a033ce1903ba210c03980671d820bb404184fd0f4e368c16b854f0d0a30047848f190622220c7cb880b06d63de44d881651e6e181c5a784390d2e18440f0813513a1037e3c6843880832dfc2378735100e12c42dc8cd10faa090c34380df007e08640ee806709fa01040b68131025e078201fc03f16fd037e00180df11021d14423825d00e62d92056cc4901621cd4403899d166a2e1405c82e7096216e40ac887b16fe00245d680f913c6278460781150d0e19f405683230d26019c17781dd065a211c1b3835f06c2173c07b80e903d2000c10841598162201c506899d166a0b9c2dc8485157200241098bb3178a184c5a98bad178e2e8c5bd89eb110222dc59e8a78822b283424685b30f0a02a45e08159065d03e6506892d0b662e8c33e8c57105900fe0bb803f02d9037e06e80f91751033e48b8d391a4e37e40328b7e8163349c2498df105e23ae4718840304f202c46d184a5061a30242aa8b851a72245c0a68ec10aae1f9c59c85bd055620545c08f9f049204547c284ef18da02744ce8a0d166a037c1848b8518da033c5bf430996fe00ec4828817029238147bb834b09da0c8c184820505f60b5c34283711e6e274c4418f9710160dac7bc8127190e32446db437190ee0e5c3098042861321cc51489fb18ae22fc37e428990163de41b5428793e21cea058c11517022e1459c809d18da2aa429985bd055620544ce8a0d166a037c05886cb0d8e0a1c2fb8b7f065e2e0c0a4859118e90a1e5c28c6d133a2cd406f80b10d8e2aa42998413065e21041a581e8822b2e141e78b8081bf035c06f867d121902c608a8b8518da267459a8a0d05ce02e42588533167216f45c082ab0492036c0ed818300e602c4305821d0c6218bc366848d0d0e257c5bf82cb13be1dbc1dd8b52822b283417384b117022ce404e8aa90a6616f41558815049204544f089d716fe0d2c0a482890a162edc0f485e113fe0cbc27188470fad045655485331102182c08a81e900e62db41444149970a053c0a4422187ea0fdc4e5830882c3002450688070b722e1c5c1873114c624f208ccb2b07b6283416288070b721cd43f58aa90a660f04429842d076a045444086350c66142c03981190d9a1cc4217873f050e29cc56a8ad7160a23dc4d6858d0ba21a9c0b0822104a227dc3808aca86d73e14277882486d30ae432943658aa21f1a00dc46d003507ae0f581f3030502f62dd80bc869b21ec3ad434b985a0ee440a8c92868f16e41a3432f8c620cba1a4c63118350d1e4038bac859323142dc8b4f059217a20aec5b9179618cc2ce8427165227ec004849517860a7c1e684b70f5626244c082fe82932e04124874108ae09d404f8573029205742b7433d923e3172197c53f06f908be70d8999132a073c117431f918a2d3c2f480bf12150c762df8a86862f00ec5434309858a11c2183c49303a236da17ec8070b35030648d80c083cf0b6c25f806d0e06079a175c03915f90ac65c2846f05d50a9e6f88c2705610836153820c85eb0e3c1628b8485e309e408242c79d723b0416342eb8586111216ec84700e6250c19542c79802245c273427d9a4e34e413e42b99a4e1c1215ac8e90fcd0ac655f87070a590ab65a285aa85232c2414842a39e2a0bec089819a82af3de40ab827701f60aa443f80e683630aa40ab81b08537115c06c8a25027e14d42094297908a2aa452f427d922e09f2149cf77033506567bd815709de057c0ca4283936205c67bc815704ee0a0c0b8428f85d200ec7848272837706ec073428389de3e5a13bc4ef02a105be7bc815709de05440b741c585b616f405c8a9f145613544d089cb055a28d41b1835f09f6071422842759702092411b427388f6074a138c9d30626057c60e816f81f63e5c0b782a884c72834131426d965a2b62134c03b17e9098e587872516560bc212dc297124d094e7668eb9168200ec11641d5990e0752117c9eb07d108b6760820505f6066a0cbcf19171a0c4416b819684570acc33b422580662e0404d80330771083e50089f5057d082655c81908407) (q (ReplayFast.packedGroup 6 0x2e142378b5904021c4a022c5830c5e165455e821c806f0324022803700b201ec5bf800701a203c45738add10b62e1422b87c50f51043e3f2871900a103c612f80c881a303241ef8b84819300dc30d8045806e016406480d101e2011418d40f196fe002c57140d18b720162064c00716fd011603d805901922b5457380d10b722dfc01b8059008a103c4fd80f1187a043c318853f0f65034602c807b006e03245c28b7f14ee0b9c16285b9168a2b9c5a58ad50fca11bc09e848509060584207818f0ffe07a44eb843701a2211c08a404590b61f944fd821b16fe002c02d83af008a21ec5098938831f103c65f413d88de064208ac46f18f5032601b8059000e2dfa04fcb33058a1c7c3f2880716fe002c237827f03222d4c4408c1e80b301645c08b851672027c04e88fa80b300dc0da8b8500f600dc02c80c910f604541ef8834822b1674575872315ba2b9c5768ad5027a27ec469866715161b3431882108193016401b807b15d61c8c5c28add15da04f40dc885313f617241918b7f0192216c0774059806e01ec02c887b04c20b7c56a8aed15ba04f4575872315ce234c3338a8b0d9a18c429f8b390b7a21bc42c895a80b300dc03d8aed15ba2e045c2813d15d61c8c17981b913b6278c4e789e1181e214c191818f065e0454130805903c219dc2de89a113fe07d45a881e516ae14dc27286bb0d6504563188b81170a01ec56e8ae715da2b5401b83cf055631b459c88150b7a19dc4ff81150456184c3438ba1134108ae25882f30b9e211c45c80730bc21fc43af8bc11485063e78a81b913b611ec7828e311d7200dc2b48d2709263814085840300f62b545768add170a04f45b588531d9a19642358323139e3cdc6078f9f122e34e457381e9031e3ddc08783551b46129403f8513134638340578ec100762afc2ab836505f63c244e98f1902ba0fac62b8b88837300dc11581b910dd08ae01b807b15aa2bb456e8b85027a2b9c57581e9031e08ac2948786831f0f7c22b818f075a15bc55c8186845707a439186f503ca199c5408a8a83c322a411541b98b7a0ee20c7c3d9170104f63ab88151859043e36e81e91082063a03dc037021e07845bf8007170a08ec005885b00f6186c1ef87c500b901ee0f08b85047600dc0878b7f000e2ca442d85b900161f94506824307be115c23087c5187206e43ed813d05fe27e419187fd00f5090e01b81e1021e2dfc003823b001616e4506804590b61f9420789fb043601741a08ab910f601140c881e8847708ec5c283eb099e31ba11dc037021e2dfc003823b0b72002c571423b806e043c5bf80070e56030c01b8b7f021e001c4018aab187a08863f2894b0b72086c23f421f9a4e3c247858f05190e0a5c5b08da309d9043e5bf82bb021d086e46f83230a163352101c52f065d043e01b81b503c22dfc5c282030b3a27ec01b8425165a1c942e480c910b6080419180ef11a61284390868315021d4c3ac82a10a16043c10e41b58e4a2cac11d8828821f16f411a40ef8cee23643668545021d03262ce89fb08ce30f4523821f019203bc2ca81b5046a086c2de854b1989087e4fd832316f6173c60788410f36142c108c53f0c5216f44b7420383c200dc5bf82110a623b347188eb9092636dc0e88513020a100c32c80af18122d042eb82b90996268c01d8ec102e60bec1018b8507be053c23086431859080e7c28f151f3e3ddc13184ef08f63c1478481fd1e32080c79b8b8518da0d2c1b883b884232e141f58344840318bc2c186d7102a08d463c823c808b037414f85b910de1ffc40789e11112275c442804483fb3c5423d84a283c300dc5c28b7f10a60f04569828d08de0b14253848516b2284c1fa8221139616ec50587370e2a1c4c58541618b72002c5d441598c2e23ba0a0c47b171903fe23d86688163034c07f4037806e2e141f58344808337c469382c6806f010401b80b1170a0296403829713b621142dc8a0d16120ab402c800906021334595873501aa16dc41e81e50d0612840528a8114fa29fc14d8a230616104c3f0805f0a5e0edc5e08931121902b64228b1114fe31ea030c79d1019010601b8b09141a2e141628845016216e425882e7008202c401b89db006a26aa020cb7f08de0a145ac8b6316760c2c12e81db06420f041d040379e0a00dc2988ecd092637c41788eb9170a02b41fa83f700822dfc6208e2f08061964235881707be3ddc7cf8279060e37e41868c0905d2018479b8db702c236dc0308f371e0a00dc5c280ad07ea0fdc02080b116fe310471784931be209e4183830d18120ba46fc85311d9a0bc475c84030cb211ac40b83df1eee284c7cf8b290572138401d8f0902b2321c30b814113a611ec0ae41619e2a11ec3d382b913a61384134815d89de3e144418f970cd226c431e815f0511056669c89171a4e15346d1859d02320582030cf05006e2e1405683f507ee01040588b7f188238bc69384931be209e4183830d18120ba46fc85311d9a0bc475c84030cb211ac40b83df1eee245c7cf84ef1f0a1e5c1648f151b6e368c23d811305a21e9c27082d700761a147848f190622220c7cb880b06d63de40b28607190e34e42a64037970a02b40208489058a02e40308b7f08de277c1e085ad006e1e640fe878e80c302c45958807170a16e40568853058a284c5bf846f16b20d1c08c88731182) (ReplayFast.packedGroup 6 0x9440385b9006e02c4506834715c621cc03a8bcb00121b342a28aaf09422c741e6825681632dfc01288070b7216742138037165a1cd4233885f01ca2c2c0a5825f0b922b8c4fd8bcb0a961514319816d02ce0a2c34881e502ee2d2c5a280b10cce21ec545898b0442127455180ec81cb2dfc01288070b3a00dc596873510be119c01c88171b6e3ae469384931b46129428981051a72245c03f86d10ca216e41678f371be205341538c191d8215542ab87e701ca009401b82c501d5039601d834715c627ec03a81ef0a9615140b68167019205dc7cf825f1e0a07fc7bb80ff1e1218f40a089d3141a0a0c0588617054a321c3ea8c9101ca38ba076ca99062903ae5bf8a0d13aa119c403859d165a1cd442f803f0b722b8c2a5816d01620fea072c24910b903261c38290818324040878a04816316744038b830c66109c571854500ea0d1c59687350b9211245ac8131025e02c4585814b19861ff436e81e51696262c333818b053d02c60f582d9030501ce16d83c101622dfa01cc0c11e2a124c5bf8db703a2144c0828eb9007238bc2018025000e37c41868c090aaa0a5c782846b08f619746fc87eb0a663cdc01b82b90b72201c1a38f9f07ca205c35d8729065e0bb444b87a713a60c4c06485b90fd6201c1f286a5118a0b6c29982c508de0f0442983a108920f440468139026e01cc0f28ac30212095a064c03b150e04540af8f8501f6097c0dd82a881630abc0768b5f11e61a0421880b0818300e455480250fd614cc01b85b9052e172446289fb07fa0b6c59688070b3a2b8c1f286a50dda0304214841f141a02164fd81e5079a166438e80e515ee25e4586836705ba0cb44f184128107050407f89d3062613bc08a405990b6283429982ff17321c2453e8a7f09e21dac1f2860d0d761aac3bd403989262dfc6db81d10a26041479b8025006e3ae415c85b909961b4432881431d9a14c414b86591e0a11ac23d82db010a3c54003865d1be203ac70288071c1a0da47cf852d05d21e9c01c8143052e11ec0428f151e0a124c5bf8db703a2144c15c84cb0da203ac7028e0d004a001c6f883690a5a0ba43d38eb9020a194476685310cb211ac32e8f3713a60c4c01b8f9f068e0b6c554853308ce09245e78f7702de2a1c01d88431c32386c1d88549042a0c8c02c824104de04cc43d80c9113900e67c284ef141a002459580d103362a1c7bb803b0072210c70c8e1b0aca1e8c1248b6d00e6020c159877b155e2f1a099c47108920eec27d40599456016404e40eb96fe0094042800702860a5c23d8f051d72124c6db81d10a26041415c84cb0da2194476685310cb211ac78a865d1e6e00dc0758b7f04d6119c47882e1153e04cc4d0886081d73e142778f9f102e0bac1538f7702fd021616d8025118a16e4554853301d627ec2e483fd010a00945bf824910b9021606180850d5a0d1c1aa8841111d050e012811e81e3318c57c40e981e214c4301402597022e140128249047a09d440a85bd07120e541cb8b7f08be283404e804596562f1c02280cf95561c3204eca2b092d01164e78877125a2eb408c882c804b01145c082491c623ae42498df105e2100c13c80371e6e13bc0b08ecd16fe14c415d8659047a381440a80cf0da238346048b410bae2e1413a85bd013a2eb407489fb0b9228a40128f9f029236dc2a28f7706d20f4c29089d90faa3b0401d8f0509ae05cc784814303a628ac7c240e9808a05845bf8b81049208f440a8b8504ea16f45d6809d0a6238c475c84931be20bc42018ecd0cb209e406786d118122d042eb8817006e28342778f371e2a3e7c0a48f7702e214c475c8d27092637c417884031d9a196413c86d118122d042eb8b7f13b62c2442282971b460b3c270807b1456119c074834d020505c6782847b05d219a43d3819b1f0a28ac3758cb282c32e145c08249047a205413a8a0d165616f442982c516fe11bc3978b5914562eb408c8b7b118222f45e34151898a303209ec9d30626045660e81be81a313bc13840c983c21e6a022cb7f1702011413a809d0291011601b8045015f2c2c12a4045822a011202cc6eb13410116506803701922cb409e85311c623ae42b484931c0a042c2018b7f1b6e074428980af181215547668b410bae1c9402c8f3716163ddc1368af71e0a3e7c17482b913f6132c4d1803b1e1203442de80450692225c30d8143970a135c0e98f85054a1d6a064cf15027a14c47188eb90ad2124c702810b08062dfc6db81d10a2602bc60485551d9a2d042eb80370e4a016479b8f77170a3e7c15c8917099603244d1834d08ce3b0401d820501d20bec31e89d309de08040a880fb0552039c2a98f970c362e742008142827b2dfc397805980b2045615d8b7e81e33ddc78581411e32274c0b889b10ace056202ccf9f170a284c79b8f771c622e0401b8eb91a4e124c70285690e4a042c201811504da3c1402c8ecd0a62196423580f1145634e47c28b7f1b6e245c03284ef0572144c26580af0046268c1474115806e01647cf8b851e6e38c45c0891704ea28ac06440f1806e1c945858b2d15ee0346392896f046a151415086830799032669c8eb91c0a349c24985690216100c2988ecd0cb22dfc6db80650572144c26580af0046268c5a085d700f73ddc7c284ef04a501663928b8514262c2c429889b0b7a2e14162886f16fe)))) (q (q (ReplayFast.packedGroup 6 0x2aa42cd806b0d4a1bb41e682bd0852104c2158841170e1f540f980fd00b1021601f8b8500362dfc2378083965a06ac5c285b9100e16744fd82c515c631940fb88b5118604ac4a5884116b2173a01cc14101fe3cdc4e983131f3e3c140ac803909de03b47c2407f803606ac01f819d04522dfc03ecb2d0b72201c4be80c315c60a7c343854b0842059c2458212809f03c4579403f80362e040d4819d034e06940d58b7f007e01f45bf801b03562e040d4819d034e00fc0d28b850586013a03ec9cf10ee24b44f68b2d122a2e142dd80bd0d262d0c5a4807d0b7621dc5c284670eb628ac5ac8a8f0faa0a1c021407d941a216c57b804502320a6458088010fda26141b7404f970227b443b8b2d122a2e1423785bb16362d0c5a4872f16b2284c57b8b01009e2e142378b590e5e16ec4e78877125a23744fe8a8f16061f54143879a809f011408c885b102a20040218299023a0edc20688cf04a20664079403f9d7238c42498df104f22dfc6db81d1061a302401f8ecd16820bc420185550a62175c00d8b8103523cdc0ce8e051bf2383459681a7034a06ac5c28f9f0d260ae43298521007607bc07f807d01fe2e144fd801b170206742ce81a5034e1a4c7cf81a90b923b3479b8b2d1c6206ac75c8cb5018a1d6c7bb8aab142628ac4fe863d151e11c40f6802b1452212c3be8be10a962d8442680e90686276442d8683009d01f67c284ef13b2216c7828f09028209cc09e8f7702b211146438ab916c2084c02e853f1329013e28b8084807f124c6f882f11d7238c4201827916fe36dc0e8830d1812155400d8b81033a38146fc8e0d170a0ae432985211d82155c3f381a7034a06a41588f7708de3e7c1608f37035627ec01f8b851702237444d403f9f0a13bc4ec82db1e0a0adc17682731e1230045b08335017215245b8876f078a0614288834917c100a65c2809d018a1d6c4fe8a8f0276323c014401b80362e1201ccf05010500de2b58692804b19740cb401b96fe009401c8037007e1e5c0038a0d08162d3c4b0891f102e3c5476685311d72349c2498db703a2144c0828df1061a194432c8c4f1e0a11ac23d865d135e13bc6fc8d3905720d1c48b890b054e368c0a682e900761e9c7848f1903fa0c4c026846701da013c5bf80370072009401f879700363c540038c4f08f63c1469384931b6e07442898df1061a37e4506840b169e258448f881705720a9c17487a71d9a14c475c81050ca21964235865d1a72245c485814d00763c240fe83131e32368c60c880709de03b408781651c5e181c6488c86809f05947028607190e01cc2a783b1054901361a38b2b0816283443b807d0232314419180ee807f2dfc0128039006e0b1401f872b000e0e44198403f804a201c01b8a0d165600e439a833f16022d3c4b089af123a04542e38c310dc601fc01280370072280c78a8c4f08f63c1475c8d2709262dfc6db81d10a2637c41868df9141a2cac39a833f169e258448e891f102e0ae41538d39122e242c0a682ed0f4e0414328855508d603fc760846f1b460b1458683c10b8e1a5c0268e0500e616fc78481fd06263c644dc89cf125a02e4277804f01da38bc0b2860704fa1e345f0844b083a00fa03fc07d0942233c557886b17c5013610685eb0099013e16d83c1058a0abc027818104820cd41d2826704de05443b74073922e34e46f88db71a4e153c3c68aab0891017e22b800713aa002c42d870d00b9014e2128325012d012e2dc83470fe6014c44b8349110227ac4ff805e807300940588039000e2dfa01cc0b11e2a11ec09485311d72349c24980391b46129428981051a72245c03f86d10ca237c402586551d9a0b3c0128b7f102e0a9c5a085d70cba01cc79b80371b6e0534760803b05f6274c18980e5190e1534717813309de3e1478a8f37150e3e7c09e41299d72349c24980391b46129428981051a72245c03f86d10ca2009408f8e2f181215540a68ec10aae0ad401b807309de3e140588f3716fe36dc40b854d02b616fc5698f9f1eee0a8a084cf9f1e6e2b4c149407381620094039800716fd01ce01c8da31a4e34e448b8df100963ae424984a50a26041403f86d10ca2009423d803701623c5479b8b7f1b6e053460c81091d8214b42ab85550fce197409480b11e2a11ec69384930072368c25285131a72245c03f86d11be2012c60c852d029a3ae47608557020a19442aa87e70cba042442289db16fe205c6db80250b7200dc08a87351e6e0b1408f80731c5e3814601815b0b7e1e9c4e9831304be13bc076812704fa2834004892f09ba24d41178417048d04a601d82fb150a274c1898129026723b4098c7b700a104a640b89171a723cdc01b8d271c5e153409480ec822b2c1455388a6821300e46d18d271a7237c448b804b1e0a3ae424984a50a260414186865108f600dc0588f151e6e2dfc0a68c191d8214b41b285550f4e11ac4e9865d0626042401d8a8709de03b2087cb7f08ce23c455d8afd02ea152c0e2410988f602c478a8eb91a4e124c01c8da3094a144c6f8830d1a72245c0258c190a5a3c140a68ec106ca1e9c08286510aaa11ac32e8f3713a60c4c5bf88171b6e009401b811f1c5e15342df8a8709de03b60af8f9f04be03ec7bb8f79036103ae2778f9f027903962778f85024e3e7c08a407381722dfc23385ad00e5020e0ac80828163) (q (ReplayFast.packedGroup 6 0x197400d8b81033a38146fc8e0d0a4200ec78481fd06263c640d381a50d2606a4015846716b21e345b08c870c0e059402140259f0a13bc5068b2b008a0cfc4008813160a2c041db81631eee3e7c01240439f3e32d40214041970a006c5bf846f0056010402c8909035624ba02cc1ad035e124464b40439eee05ba020cb8500722dfc0158059058a2834237801b03562d6416d83c113ea21dc2dd8041100e0d1c0228043055e125c239838080b32dfc23782c5005627d443b85bb003606ac5c081a916b22834035802b10ee273c5bf846f1702006c0ce82c5007211ec78a8d27092637c413c8db703a20c347188c091d723c146fc8e051c1a2d643fc8b3105da1e9c17886510aaa11ac1028ec100a22d842df8f0903fa0c4c78c81a70352245c69c89d51eee01646d184390c0e05947cf816e80d7011459588151002204c19f8119160a2c0402183b70c5e173c4ad8a2704a2123202cc2c5092e031404289fd02762742028cdb706d22dfa015c02b1d72124c6f882f104f2016414b8da3094a0c343288df900d62e142988f370072006c0d58b7f1b6e205c16882a70aaa01ec02c829700d600ac5c28b7f141a045442289db003606ac162846f099a2cac5a5805105ea0d4c5ac87e1015a12446408739076e24bc49988a30d0622ec538407b9d9a2d042eb84cd0262014438b8e2f09c202943f0825d099a3e7c3d88b4b141a045414b884513b62e14497807b1222173414d85350942104c49988d3154617940c988e111621dd202cc03908f63c54782853100b23b3475c8d27092637c41788279122e34e45bf8065061a194432c846b1bf200ac5c28f37003636dc04681a303521bfc2488a9b1c0a38bc22382e91c1a0da47cf87a70a42274c01d8f091e32057422b8f76811b36dc15c803908f63c54782853100b23b3475c8d27092637c41788279122e34e45bf8065061a194432c846b0cba37e40158f851e6e02c46db802b00d600e423d8f151e0a14c402c8ecd1d72349c2498df105e209e448b8d3916fe019418686510cb211ac32e8df905b62e147c28f370036067411881a5034e38143498e0d06d20e740c6852d011a0ba40a687a700763e7c04e40b19c5e302417487a701d62a1c01d881709c1027654380d080b301ac0158b85003606ac02c81a306fe124442983471656201c07c4059807211ec78a8f05092637c41788eb900d600ac5c2811f1c5e100c13c8b7f060e0c34604855508d619746fc8db709de3e1400d80411c0a0da4706852105da1e9c084404196fe11bc0fd81f90c8a0b4c0fb402b970a006c02c809d09de14c469384931be20bc475c802b1c5e100c766865904f22dfc183830d18122d042eb89171a723cdc01c8db7057202c414b8da3029a097c40b84e700823b041028f77190e0bec31e812713a603b2058c4ef0a62124c6f882f11d7200ac71784031d9a196413c8b7f060e0c346048b410bae37e479b80391e2a3c1423d8c3b0cba1e9c4e98313102e03b4270831680b31bfc02c409d96fe006c01c806b005634e41628853055e0f046938df11c5e02c41838df905b60e8405e80c3100e0d1c50685b908ca214c4228b0904be02745ac8103117a1b8a061c08d1b46205c16784e11b6e00e40158e2f1a4e124c6f88279060e0c346048eb905e2100c2aa8ec10aae1f9c10284ef122e01ac79b8f151e0a11ec17687a713a60c4c0468da3102e03b4273831c811b201c00d81ab0a662aa41ed808d08660f44462841303ca041c42083810a1502f626a81f906a102c6162849a80572e1401c801b00d608c40d281a70d26067470281a91e6e3c5469384931be20bc413c8eb9141a0b6c1cc8a0107822dfc69c8467122e16e440380650dc60d246fc830d1c1a194432a8f9f0eb632d44fe8f7700562f8404e8abf1e0a11ec23582e90cba1e9c31e89d302de2a1c01d884306d236da04ec845161231ea042cb8511b901ae2498df105e23ae4718840304f22dfc6db81d1061a30242aa8df900362e040ce81a7034a06a479b80390a6201ac7668b410bae2e147cf86930572205c270808500362e040ce80391c6206a40d38e0516fe124c6f882791b6e07441868c0900d614c41788eb9080615547668b410bae06945c2869305723e7c48b8df9102e138416d8ec100760bec1028f3713a60c4c4ef8d3917aa3c5412f80c50c8202747bb84590e8209141cc826f06da0eec5b8821f1e3226c40b740859f0a01ec0428755088a0a5c2028bde810b3ae47668b411d8200ec17d82051e6e3c545438bd3027901fe78a812080d7124c6f882f11d7238c4201827916fe36dc0e8830d1812155400d8b81033a38146fc8e0d034e06940d48f3700720b041e0806b1f0a13bc16d83a113c62e147cf8ad308de3ddc15c851107322d6432982270a423b042ab87e7045a30045b081850ff22f8445e834880d70f0400d8b81034a069c1608b7f170a1cbc5158470807f1a3c5c24039807e00e43cb4067803606bc0d6875c80b32e141f5849716fd00e65c2801b0072068c02c803f141a019a02ccb7f08ce00e41f5801b0dfe121201ccb85007e02145bf88170a623b3469384931be20bc475c807f1c5e100c32c82791b6e07441868c091682175c6fc85c9022a006c0d58d390572245c2dc88070b3a27ec2708ae31d8200ec2a2817301923c147848039190e139c6d185330fd6) (ReplayFast.packedGroup 6 0x132414a87e8806f026c029824b00de0eac16d82bf124201941ce833b006d01960d28ac480472e045a7802280c7042c08285691be209e2006c24b001a0b8c031859f0e65017e1d583ca8067014c0198b8080a7014c5bf405d90f621dc1ce405b8b3a2cb43d7404389de010a025cc3f009501660d587c90501015678a847b17b9014e48c80550756026c307839d057e21ec3e9805280ab0894057405381362cac3928b85006628bc5478923034a22cc60f869304110146499892e807700ec78c87a70c7a26c418881b709de057c020804303790136441804280971e4c10585ef0a4100fe2dc86ac805700ac564803e804b14c4012404596fe02dc37040439f2e322a020cf9f01f500fe2c28112807711ac089402b8b0a19a2014c3851e1500965ff8f0a804701545c0401b817e031a005c1250365001e012801b000e008c0058b850c36115c0a78029059a1422014c70d0312111a005cb8516fe002c0158029004a008c00d81a1033e1a4c02f400b805200945bf803f00162834011801b0342067c349802b000e216c01280290fca16e410d805b00ba033c01d403f96fe119c01180070052009400d81a1033e1a4c0c88807053d00ee0128b0b000e00a42dc842511a6199c5b9818b110a063a011cb85000e00945bf80290046002c2dc8ae28047006c0118b7f0dfe1262011cb85005216e40128b7f000e00a40118bcf00162b8a011ceb900563b342498b7f1b6e07442898357004a00fc6d182d1102e2fb40118b41008238bc4d1803b1d8205cc0148007165a03047828f09028214c42b48e050216194432c85d701fe1e5c79b89d306263e7c7bb815702b232546434041800e00a400d81ab16fe08a403e403f804a00a45bf8007003600fc0d5822900f900fe2dc85c902961bb417e4007804a00a40038b7e8053006c5c081a9005200fc012801b0356283404b403f9702006c0ce8b8516fe00ac2988ecd1c623ae42498db703a2144c08284030cb20d5c6048b410bae00947028029052e02bc6d18f37102e0b445f689a31d8200ec10282fb007e049c64a8c86807f274c1898f9f01a2055c7c28bcf1eed00a65c28b810036067423d8f9f00563c147188d27092634e448b803f16fe0194289835718120ba40128db70572132c4d1803b1e1205042988ecd1d7238142b4810b0806196423580ff1702109400d81ab0b92010c79b8045003606ac012802b00863cdc4e98f9f16fe27ec5c0825f1eee0b5c1418617190e01040d281a70d2600a2022cf8509de066c7bb814f038606940d381d70e8207b440a878103c9010e5858b2d141a0cfa020cb7f102e36dc6d18e31057617fa01fcb810036067478a8f050056349c48b803f1b4634e45bf88171c6236dc17c803b1e123c6423d8e05192a321c3038165004a124c2528513059e132c3688c0905d21e9c2988ecd1d720414201865908d619740fe83131f3e065403f80af1e6d00fe5c0801b033a2e1423d8f1500563c14718849316fe36dc0e8851306ae302417487a7102e14c47668eb91c0a00942b4810b08061964235865d1f3e00fc12f8f85008202bc01240419e6e0344543803b13460ae45f6403f9f3e2dfc40b802500363ddc585803f1e6e11ec78a802b1e0a38c42498b7f1b6e0744289835718120ba43d389d30a623b3475c8e05004a15a408584030cb211ac32e82d705722fb44d1803b150e05ba01fcaa90ce22e043fa82db0356273c43b853d0a46211c3b381cd039602e40d281a705ba0ca4349836306be0e244ef823880570114021802b004a01043f2858913b6006c5c285b90202068c01f84c30632241c181809e808b00ac02180250082170c00d81ab00a5010e0128041000e2dfa020cb8500362e040d48b8116fe11bc0158025003606ac587804108ae2adc5958af7058a1e9449f806907c2272a020c02b004a2c3c5bf846f0b12276c00d81ab108a24bc30d8a0d1222243c1628b59175e2dcc0f8872680572e140208b81005616e453b82e70086009400d81a3013d010e02080251702001c5bf4041805606a400d40399e2a11ec3d3402b805602bc012402b96fe00ac237801b004a072c0e481c3039a2c2c16281ab170206740d28a0d0e5e2cac0c881b515ee142c17b889b07821bc42de89cb06b6022c29a853310360caa015c025000e11bc00d8082804b0094015801b035600e40128c4f005500e65c081a9121224ba012cb85007211ec78a8f05008214c47668eb91a4e124c6f882f104f22dfc6db81d1061a194432c846b0cba37e40158025169e273c69c82b9122e26ac4fa833d123a205c15382e90f4e012c4858da3029a00ec78481fd1e320c4c021803908f63c5478280411a4e124c6f8827916fe36dc0e8830d1bf20ae401589cf004a2d3c19e8817054e0ba43d385311d9a3ae417886510cb211ac32e89171a7226ac48e801b1216053401d8f0903fa0c4c78c8da3009606a40ce81a5034e381434980df08ce03b403981d4808738bc2738c870c0e05940268b7f00ce03b2012cb851e0a010471884931be209e45bf8db703a20c3460482e900362e040ce8e051bf238342988ecd05e23ae4201865908d6069c0d281a9007211ec0158877139e3c540d580510b7627d4290869300763c24012803908f63c5478280411c62124c6f8827916fe07441868c0905d21e9c2988ecd05e23ae4201865908d6))) (q (q (ReplayFast.packedGroup 6 0x16e47178e0516fe00cc6f88d3901263024048837500a23c1401d800701122e1416d8091005a02542b98007170216e44038b7f052e01bc1d582db124e2eb4070884718721e54046403b811601946db804500161d8476682db08f63cdc59583c714020d242d9809d0b3a1da478a8e1b193e2cc401d409d800e2e040448099170a201c2cd86a70b721cd45bf809106ea284c24a82db078e2f1449e8a0106922eb431088bf011902665c08b85100e166c3528b7f012e16e44038735165621ec4698485152a165c2338213025a2e1a04bcb81100e16e45d6859b0d4e1a945bf808d01ae03743ca8b8710762072048c0071702201c2dc8bad16fe0b6c1d5853b012232b41a4808c812702dc13c830d008a36da046caa9170223144038735165614cc2cd8355092a1d2c096866d0b2e097c348873d0dd9022e0038069011300045c2403b8b5200e400a402b901200aa002c005007501ce002807280a30014028404f800a013a042c00504ad020e00288ec81030014415402b805600f2021c69d013101060db827700860102025cdb7008a368c5bf8db7102e012a03dc84516b22912012cc87004a015200acf7713a60b5c7c28f7709de005203bc03316fd00f6782847b007901c62088764808f011c03b8524809b09640bb8c0a802b1a140268040801b0054049800c80b724044fd805a80b3024c00a82e280830164002804080db014c362406780de021202cc059055101966db8b7f006637c414e405380a6001a02cc0e70009007e2c8801f0f0500165c2800700020012009c8070e6a2cac0048661068100165bf806f0962016417383ab065a0d9c0168013012a13f403280051656019c009809516fe00cc3de869280cf0f1c5008a0d01ee019c08c84670909019e4038bb680270b9c016806f096201641d5832d155a0e7c37f83390676127c00984fc80cb16e40024059961200145bf803300b2313c00384c905be00b403783ab07be12c40d781ad0dfe2fdc34f86a9052a0cdc199405980b206b40d7849105be12c400288070b7213346278a0d16962d1400383ab0dfe01bc016869f088e280455580a9148a211c053833280b3016412c800680b30b7c5bf8033096200142dc8c4f141a001c03781db01b62a2c02c87bd14020d62002c0051701016600484cd100e2d140544013812a004a016c00f00220b3432b401f82362e0a000c007003e2e045178001138626f4041400180ca007c5c08007145e06940d38693000a026c41b8815141a01644da8001004200b2032c01f1702001c51781a5034e1a4c595809b138220dc17b89bb12120eac05c806f00d62244196836316fe277c3b7406181b6036451f401f803e2dfa02fc0d90c8d00be31b80b2805b0eac357802d042d008e0f1850301960d3c47981d70112287a00fc2db00660234003806500be211c1d580050e6a008c033806f00f61a84258806d01560264555801f005e09640a3876501b6033440385d30006022c3668a3b150216445828ad700e212441fa86fb03ba018436a40718b2229f450688070e6a2cac5a78c4910ee044436a865b14ae292c52981550a860c3a00fc08d0066001c03783ab00ca01ec1af8363096202e412c834f01a601e40408071003e124437f8b550909019639a8b2b169e0194027406784b2036422b825b0d6e0512032c065019a26a404b8007011a0eac03782db00ce2d3c39a8b2b00d5019e0368067065a211c05586a101322aac302841281330964282895880cb26e44d789a9012e201c2e9808d0e6a2cac0458b4f05b6001c032806b01362bf41d5806f0e6a2cac0368067065a211c05586a10f7e2aac2e7841311be2a44356874b0ec9025e39a8b2b169e013c48e891f121502364848b4f161228344b9408b800e0b342e986af13ea152c4ad83ab005b0264016825900de20e203fc17900fd00d601a8b8480ef2054403823e806b001c484809b05ee1e7c003809b049600d416682cb0fd201dc11b808b026223b2045c665118a24ca03bc2cd05961fa4003824b01360084120807716fe28745098933118a235422b81530add01de16682cb0fd2001c125809b0482205401082f7006a316c595873500ee04c4462893303ea1a0c08b8692810b2a84055838a810706a40d58b2b009d01f625c81df016a0cb203dc4b105be0cb202ccb2b15e601ec6534001800e2d3c5c080170022001404d83ab05ca016459584150002284c045838b067d00065a78b81000e026c5c08485157227d443b87d9000e093c000847d00b22a3c59580830b6601f433e8ae8810719045bf407f89f62e5a03ec9f506ba04341f84005800a2e12024c4ab09090016003809b000a035c06e853f05e6012422782b310f624b2024c0070136193c547850c800b2dfc03e800700a6246418285b90136092c5478bad05962df40d48c07075612c417387bd0d2631ac006859f009200bc3a18219000a07a433e877e80fb001c02981a901360c142dc82e7111a28045568a5901b601fc50983eb00a613242dc8415165604643568877108201f203fc00701360b9c4468a0100de0eac25881a90496267443b86f3128e0ce4196407d830e2a0455c816880f72cac65540779656213a039cb0912662772038c07700e20762019c033000d01ae5068bf080d30b6c4184021984a2e0200fc021003e05f43dd406787560c9a032c0530d36) (ReplayFast.packedGroup 6 0x12001c089000e00040078b81170a004416d802d00ee13cc004806f07561b345fd80a9000614fc316862b1402167c12c83590142067c1038022802f001c00882db00ee2e1403783ab06520cb4000800706ce211c2798a0d16562a5c07b80d301960d3c34980030d9a07a40388417023100560078e2f1a7201dc6f88b8107b6012c0088f05016e09e413d830d1812023c00582db002e00340078e2f00ee37c469c80b704f22e0400983db04f6002c008804b1e0a0c34604808f007a1a0c0048735165601ac5a287cb002a001c044800f1702004c39a8b2b00d61f2c5a28b0d0246002450683ab08122a2c1918a4d14aa02a45cd887b00510056250890d002a2fec29f87490071005e0448007001a00447bb803d0c7a07d45c2806f07563c1419680570282274c02080e300a9004e00680771be20044782800f17022e147178065002e0f6c13d800b061a3024174803d1a72012c02b81410026005200bc007002e003c5c087350b922a2427a85f91795005e00680651b6e004403b8df11e0a003c5c28e2f1e2a11ec69c804500160c3464f8c090026005417487a68027001c0008b7f09562a7c00380890c8232a2008cb7f0002001c00984f305ee003c5c08b85165628340088ab908ce24f408c8017140200fa00bc089000e00045c283c70d3e10fc16a4011800202240038011141a003c5c08b8500260bdc279891118b62cac00b8007000213cc5c08b850e6a2cac00c80890002001c5068b8509e607d4349869f140216e4371807a803301cc0f689fd0091005e08c801703ea128434f8a81140200fa00bc007011228340078b8105ee2cac08c808316962d1448789110e6a01cc00b83c710f62e7462580a2802f0004506800f17022cac5008a890a8a27943bc862080230004003800f17022e1400984f3121e244400886ed0b35004e0078b810e6a2cac04040118002001c1c9814f0b69003e000800712322dfa006c0891e6d00065c2800700320074595800f002600440278017004204c4003801d001e005c0108085000e0b6c1d5801900a601bc000801b001e005c01087e90136092c5478b0d004e019c4d280790e860034349401b800e006404d839d0755005e00380190002026c00b4013800e000400c8013193a00da009c0070032000404d8017000e006404d8a8f00260044595801d009e003c01087cf003e1f343f480011552151429f83ab05b614cc1ce805d0f3604b400d866d0b3e165c4458059004e1a4a009c00700320004012800f01362a3c00e8b2b00220eac00b820f00ba008428a804f168a004a012c00700321052008c00703561cd4517400f800e0044166800f000232a200ecb85003200d4003801904960bdc029806f07560004016809b002e1fa403e839f1402229459583a707862a3c00e828101762f442dc873516fe099c0bc807f16aa032c34980590bce15e4023401d96fe001c0008019006e026c17b8aa90496014c299801d114a00b400b87e9151e0eac1cf83c3074e01bc03e8a0110f62cac11b857b04ce1cd44628025161a12f45aa802b15ca2d143e787cd003e05e4009853f0af21e6c243824d0cda222a015c735165628345f84025800e1cd400c809b151e21ec595832900da211c03885cf068e1d2c191401d800e10545c2401980322e1416d808a8033001c5c0808900320eac014807700de3ae47668e2f0066368c4a68df104f209ec1ab8c09168236dc5c28b7f141a205c7028063080614c432c82591e6e34e41a385b9009630fc1a4881f17d200bc01588091556115c7bb863d004a2d845f08995003a070439f402f9656112406287708053280416d83a080332dfc00383ab05b6001c0198b81170a006402680291e0a205c7668e051b4625340318e2f01123ae420185310cb221ec03b8df104f23cdc0178aab08ae3ddc40385b91a7203d41ab8c0905d200f40188a210ff22f842fd80750a7e18e431580391402167c1a785e3002900c65c080891e6e3b3470280331b4625340318e2f1d72100c29886591e0a01dc6f882791a7203d41ab8c0905d200f431e87610b7200ea017c007003200cc12c8505172e04fc0188007006605ec00c804d0052080c5f08ecd1c0a00cc6d1894d00c638bc0448eb9080614c432c8f0500ee37c413c899b18120ba401e8f371a7203d43b08b3100ae05044e98313005e001c5c083470b72201c43d873516562f2c09585fb0f0d00be02a81e71eee010200cc00700ee00a47828b81170a00cc40b8ecd1c0a368c4a680631c5e022475c84030a62196416582cd1be209e479b80cb01b21c441728f77073e280401785b91a720d2407a83570ec23024174803d0c7a00645f0803b9662207c0128b6117d230fc6db4019800e006400e8042805f001c04482cb01961c4416682e5073e075c05c825908a604d421d812f000e01bc0598a01100e16e401787330c4a167c2a583c30bda05ac0e3808704660cb2014cb81005221ec422822316120d1c0304029800e276c422887b04b21e845c081150e6a2cac0418081071a2d2c48881cf01aa16dc403803b0f09009675c880701123cdc39a8b2b190e007c014814113a6010401284af15c604ac782853f00b5022e0038089106101464b48264802f001c00880170596253a01dc683071a0792019c03310f6025a019c0071702201c2cd86a70d4a1cd40448099170a)) (q (ReplayFast.packedGroup 2 0x29b2001c00300ee001c02f80008007001c0448003170a01a2001c00f1702004c69c800b002a005c586808500ee1cd4595801100d61f2c0048a0d168a000c6f880b704f23c14717800500961b0c35e8a42801701146db400580ee37c4005830d18120012004c3cd0a8a0142002c00d08f63c547bb808f00ae) (ReplayFast.packedGroup 0 0x8807068e000a000c001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000a00000804000a00000000400000008a010000020240040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000a00000804000a00000000400000008a010000020240040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000a00000804000a00000000400000008a010000020240040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 45, 53, 76, 85, 87, 91, 122, 157, 159, 174, 183, 205, 207, 229, 231, 234, 243] 0x804a00000a00000804000a00000000400000008a010000020240040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
