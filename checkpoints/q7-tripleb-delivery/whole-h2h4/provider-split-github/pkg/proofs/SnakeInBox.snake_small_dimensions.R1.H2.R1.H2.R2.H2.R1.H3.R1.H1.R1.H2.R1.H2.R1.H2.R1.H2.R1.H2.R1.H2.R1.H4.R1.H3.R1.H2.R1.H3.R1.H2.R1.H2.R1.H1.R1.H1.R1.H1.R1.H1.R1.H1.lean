import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc21742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c437831) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3646a855)) (.fork (leaf 0xee19c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda19416825)) (.fork (leaf 0x16629451883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd159b244)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619431843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x6704e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x20220430841) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11e88c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b44682d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e638c698b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdf5b736c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c6588f)) (.fork (leaf 0xc217c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb956b236)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd8daa248)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e899) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13623c45883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x120890)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe45c1380)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ba1742d81d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb5563234)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea35462895)) (.fork (leaf 0x398370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd55a3246)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1d432863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11f88e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee35c5b897)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x144858))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12789e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842c851) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x11d80a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdc5b1360)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c48821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcd593242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1b235c6a8d3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x110197) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe75c7250)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c658c7)) (.fork (leaf 0xfa1742d84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762744d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d432835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb355f2bc)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0xee19c23827) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x123816)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c66851)) (.fork (leaf 0xda19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2102202402803004)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac71863)) (.fork (leaf 0x14624c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be33c4f88f)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe05b9370)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1be17c2d81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xbc5712e0)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4778ed)) (.fork (leaf 0x16224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdb5af24a)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcb58f240)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1a233c668cb)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe65c5250)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1742a81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11b806)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7a0ec1a833)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11218f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124818)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e234466851)) (.fork (leaf 0xea1b434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc758730c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2ec568ab)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf24e)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x4e01c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc05792f0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b435863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd219c32863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16625449883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcf597242)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22644a889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x129822)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1742d855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb255d2b8)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235462855)) (.fork (leaf 0xce18c23827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1941a825)) (.fork (leaf 0x1662ac51883) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd259d338)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1e2344678cd)) (.fork (leaf 0xd619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x6b056)) (.fork (leaf 0x1be2844f81f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdfdb836e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 9 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be33c6384f)) (.fork (leaf 0xbe16c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba56d236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xda19426845)) (.fork (leaf 0x1d22a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x114a27)) (.fork (leaf 0x1a224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd9dac248)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae35469853)) (.fork (leaf 0x1ca1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f89d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668c5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1288a0)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be3446784f)) (.fork (leaf 0xba1542681d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b627c4d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ea1d432855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb6565234)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa3144a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141852))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd5da4346)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca19431845) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11620c05803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc6d8623e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2ec4f89b)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe2dbe24e)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10218428821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021f43d86d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a432849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4688b1)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744c821) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xce595242)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe7dc8250)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ba1742d84d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1762744d88b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d432855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb4561234)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd45a1246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234467851)) (.fork (leaf 0xea19431845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea39462865)) (.fork (leaf 0x18628c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc4d82302)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac3282d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17e2dc4f897)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe0dba372)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbd5732e4)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba16c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb035e)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x121812)) (leaf 0x37c3f8600bf1742d85703e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3ac678cb)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc6250)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e32c6388f)) (.fork (leaf 0xc217c2d84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb8569236)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1722d41c835)) (.fork (leaf 0x1131a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11518f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd7da8248)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1a432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12222408809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15623445883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc8589310)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x1da1b43284d) (leaf 0x115623444))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2644b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe3dc037e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xce19431823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x5702e)) (.fork (leaf 0x17e2844f897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x2022043c841) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e440879)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16625c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdedb624c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd219c23827) (leaf 0x131832))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1422741081d)) (.fork (leaf 0x340380600a113826048020) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x122894)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc758e3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe95cb252)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xba16c2a84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c436851) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb1d5c2b6)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee19c31827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x15a29416825)) (.fork (leaf 0x1c629451883) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c244)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x6a054)) (.fork (leaf 0x17e2844f81f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba15426845)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd95ab248)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae35469893)) (.fork (leaf 0xd219422825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15623c45883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10a16d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba354668c5)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x128820)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1742a84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17627c4d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xea1942a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea35462855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd5da4246)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c48851)) (.fork (leaf 0xca18c22825) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be27c4781f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc658523e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x14227c4e89b)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842c821) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11d88a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb224a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844e899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcdd94242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe75c738c)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be344678cb)) (.fork (leaf 0xba16c2681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11a804)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544a855)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2444788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214426849) (leaf 0x123896)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x610a212422843084)) (.fork (leaf 0x13e25c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da39471865)) (.fork (leaf 0x18624c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc4581300)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ba3544e895)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe0dba24c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe17c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2844e81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbcd722e2)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdbdb024a)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1b432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844f899) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c6586b)) (.fork (leaf 0x13a2444688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcbd9031e)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5388)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb7d68236)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1111a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233448851)) (.fork (leaf 0xda1a432845) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc7d8830e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1942682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac568ab)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe35bf37c)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xce19431843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc0d7a2f2)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b43582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x13625c49883) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12689c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e636c69893)) (.fork (leaf 0xee1a433847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x112a23)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d432855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1bc33847) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd2d9e33a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c66891)) (.fork (leaf 0xea1b432863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x79072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23646b899)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe05b924c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2844e88d) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbbd702de)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x1722c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1161ef)) (.fork (leaf 0x14224446889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12581a)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1b432825) (leaf 0x130830))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15626c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be35c678c7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1458da))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe5dc4250)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3446788f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb6d66234)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x720dc1a833)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x11018f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd65a5348)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233464851)) (.fork (leaf 0x1ca19431825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1922a444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc758723e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da394568a5)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe2dbe37a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x87)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021f43685d) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbfd782ee)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d21a432829) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1d62b45588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13625449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b324a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e635c69853)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea1541a815)) (.fork (leaf 0x14227448821) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xced96242)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb4d62234)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd4da2246)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234467891)) (.fork (leaf 0xea19431825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea39452865)) (.fork (leaf 0x13224444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11f80e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a25449815) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12781e)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c4784f)) (.fork (leaf 0x10aa13) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x116a2b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbdd742e6)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdc5b124a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4c821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19a2444688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x121892)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac6d8cb)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xc217c2d81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e42c839) (leaf 0x125643274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb8d6a236)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1a432825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1322240c809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19623445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x120810)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe45c124e)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1c619c32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x6604c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718a3)) (.fork (leaf 0x20220438841) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11e80c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45688d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16626c49883) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1bc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x10e1a1) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744680d) (leaf 0x140850))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd0d9a244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22dc56788b085b7228c52142d9916e2b4445a42d38a1208020d5ca3d03622a240d540e79476039a168ce7102d239ca167ca3d027a06c2166ca3b01cd06560738a3a81c328ec07040a5814a065451d42cb9b4636da164ce0f02ce3842162ce9105890b1e51d80e082db05b474d42c582da3a62160c92d14890afe3a386b502271b1c08986c4857b18042e042bb9c86127c722416d9d2a05b474b42b7856e28ea15cc6ff0dfa0532158c87505610ade32a8ad30cad0ad637d86f902990abe1578a388567291448d88b4856321cc0a641b1836228f2157c63115a618ba156c9eb13de294a155ca45116a2bdc457425584aa290a154c87b0df6182c2e042a790f20532152ca4105462aa41b342a386d62902150c6f7148d0a7e0b68520853b11bc23b80750936053a14dca3d027a13c40d3412f915a04bc4594299827a122a14bca470de20a4e4f089c4852304c4114428d947209fc04480cc85171b4436b826c835706ac51e42878e9e1d5452942838c6a28e2139c90f123a294a136c8bd04d909be47688e514a5095612a889f04db23040a842678c7228e2132c0a3043d098e07580ed029d098654e871284bf217c431814c84bb08a4545822484b7102c51c42599072290212aca431136050444f425386e20ddc0a742519d6e3b1a0e8c1d11a2d093e0e88d1484730744689422b83a23442111c1d11a1d05ee0bd8c30843b05ec617421982f630b210bc17b185508560bd8c28827f04fc6114213827e3082108c13f183d083e09f8c1c841704fc60d418983123012104c1891805081e0c48c00840b06245ff41ef83122ff20f5c00b17e906760ce8ba283d306745d041e7833a2e7a0f1c19d173906160c28b828317062c5b941e183162dc20c7c18f16c906060c78b6282fb2d540be8181168d077e0be8b4283bb28dc3d241db94661e6a0ecca370b29075e519858483ab28e401f80c883a7038451d41d19a16000468641a7834e28f20e7c945128e05320c6c18d0d99010e51f834700860d3a0d6cb7b16fa067e2ec8a42832b17b4522418997f205845fd413f982e306409f8a3c830f301c5418c08830730cc61a817f82e628f20bdcc2502ca309a0bccbe517c62ee453e8bba80172e9c005819b033a2f7c0bc8b9317462ecc005819d030a2f7c0bc8be1178e2f245dc8bbb175e2e840cf8b9082f32f445e78b8914f62e2a005c1ad039e06745d2819b172e06545c3818b16f206240bd817f0306061c0bc800b1d8a3b0c584400b80162c5a0bcc1791649061e0c38b2e8307060c59e417f82fe2d320bdc17b16b906260c48b6a839f2e9c5db41ad833a066c0c28bcb179a2ee45dd8ba717662e8c5ca819f97062dec53a8b7c82fb05f45988153166505f60be8b34833b2e640b18b9a833706140ca8b84830b066c0ce8185030205f45ab8b5916a22d145a38b41166a02fc599419d831e2d9a0cdc18b16e906560ca818f03122da20cac18b16ed063e5af800316c1062e5b6815d16dd06260bd818516b505ee0bf817b169505fe0c1817f1675060e0c381831659061e0c381891d863b04583418980162c520c3c179164506160bd8181169105ee0bf817b167105fe0c1817f1655060e0c181851d823afc582418580162c4a0c1c179164106060bd817d166d05ee0bf817b165105fe0bf81811d7e3af4581418180162c420bfc179163d05f60bd8b2702fa05fc75d8eb915fd05fe0058b0c82fb05e458d417b82f605f475e8ebb160105f60058b0e82f72c740bcca351631002e5188b0a80130024560800a82ef002455f800a82db002455e800a82d3002455d800a82cf002455b800a800f0024550800a800b0014531800682cb0014530800682c7001452f80068007001452e80068003000452d800282c3000452c800282bb000452b800282a7000452a800282a328dc5198a4e829f28d45188a4c829b28cc51b8a4a829728c451a8a48829326b40054147926a002a0a2c9330015050e3dc800682831ed4003412f8f62001a096c7ad000d04763c0800282371dfc00141178eee002a08ac7710015044e3518006822317d400340fd8b7a000a07dc5bb000503de2d4800681cb169c00340df8b4a001a06dc5a1000d03562cf8006818f158c00140c58ac2000a061c55f000503062ad8002817f156400140bd800e155c00240b9800e155400240b7800e154c00240b5800e154400240b3800e153c00240b18006153400040af8006152c00040ad8006152400040ab8006151c00040a98006151400040a78006150c000409d860e001204dc3030009026617f8004812b0bf4002409385f60012048c2f90009023617b800481170b4c0004087859e000203fc2cb000101f6163800080f70b04004407982a6001203bc14f000901d60a6800480e70514002407181720012037c0b5000901b6059800480d702c40024069815e0012033c0ab00090196054800480c7029c002406180fa000202fc075000101560388004809701bc002404580da0012021c06b000901060348004806b019c002402f80ca0012015c063000900a60308004804f017c0024025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x310a0f7cbe90359060e1cb8183042a082c6058be703dd060e0c18c36872f2f4c128cba9177906065a0818083d32cfc0c0419d84a206740f48eac833b067475a425184a20e5c0f48eaa872f067475942d185a239bc1cb8e6485a30b4473c43a3874639b41cb8e6287470b4473b437f86fe39ac1cb8e6086ff0b4473a424f849e0e6c706424f8592386211cc2390736382a11cc2c91c2d08ae115839b1c0d08ae1648e128433086411583891a6908ae1cf8d4284330e746a84217842e08641c48d3284330e7c6a04217873a353a108c211042e0e246984217873e34fa108c39d1a99083e1078211071234ba108c39f1a79083e1ce8d4a83a307441078cef19f5083e1d08d08840b093c1028cef19f108161d08d0683c708e40f18cef19ed078e1d08d0483c308ac0f08cef19e907861d08d0283bf077c10c818f181e08420efc183187506b60d68217041e081460641ad830630e20c0c1e306fe06b40f0818103be0e8a1a7c57f007e28e2196cdf9081a37da160c2c1147610b4520892914890b560008a3f069e010c19682d486bf0624193814d0b1e0d7a0f5c51703d502060ae80a30101058613e81290401047e0ae85c70b8104660b0843d023e0462232c15d014602021acc15d06b1118e0ae860106b111860a9835e844b04c4112445f80020b7421d82d488bb246c49483f688b705840b58139023100260048a2e88b3057415e429993ea0a62154c15d0551115e13f827484cf28e43198acb04cd05560b2849d026606d40928154825f04bc52240bb82c602ea229c0010f0911464198a4082ef05dc29c40cd819a28e2227c631147111063178a38887f18cc51c443782c617fa21ac8b5148910ce4578a44886322dc522442f913a290a214c00105a910860b38938883720f45204419906e290220bc161023110560b384368827057404040d181a228e2064c0c91471032e0658a38819f033c51c4347868e28fa016c15300590d161a28a3e86170014185440782ca05520b4c1690a0906a60d48a3c858705843434007800e0b0a1b2c365148110161a78a3e869b0d3451f4349869228fa201c177144d0db61b68a4086c70d8c52043fd916629121fdc8ad14890fe64e58a4687c7002451743e19386291a1e8c9cd148d0f364e48a468797271452340dd81ba28ea1e4c65b14750f1e0ae85c0878b197c51d43c38caa28ea103c6591475079e004853a807f00fc51f418f840e079c5f68bef17ca2f8c0bc83c303ce2fb40bc8be317ca2fbc3348bd117aa2efc5d3818e878728e40798bcf17aa2efc5d3818e83cf079c1e183c503ce2e9c0c78bc11752078c1bf81ad03c206041d181df167e29a45a043c583ce2eec5df8ba7031d0f0e5dc8bbf174e063a1e0ca390e8a175c14140e381c628ea1dfc04b029d0e8e1d18b5285db0bb474543bd85da3a220f3c1e717b506b60d68b7e86ff0dfc5c643bb83fe2a1410143b99afe0de46c043b7996e1c8c65c43b59ba2230c6e94099947e0d1c04c8348876700140a743b19986331465b8cb919562a7c65143af948e258c4e2434b869628fa12dca3f069e299c1a541d584b607521d6c227043e124c033832280b7016c2c88a3a8757262c1b343a9948220ec24887a3148906be0d78a3c86772904187842506750e9e45f88bb14a50e96171849b08e50da651c80d114ce03320f5c9c910c2290a0cdc22d044d062635886b70299061e2f58654830b0da4520417b8d721aec0a6413f82a615a2005c187074a05ec09f818b182a06240058ba7030a2ebc0f581791785002e0f5817903362f1c5ee800b17ed0e960c18c3e830f314462783a5030e31021d2c18b1822084c10e8209830630f20c5c209074a079c5ee818b03362f221d2cbf303ce2f645e78bd117e22f9453f8be283cf062c5e28ba7031f05f45d5418b82fa06145d8417d83ce0e941d3818b031e0e8c0be43a7835a2e021d2c37f171d0e8e1d283a314762d3c2c88b50874b290451e8b5100ba2d3a1d1cb4f00b62d421d0ccfd000e33fa1cfcd37000a34e21ceca3f1a8a0c6c6a3439b873628ec70184291c090e6e70182c11c090e5e72e83031cbd0bb61768a4683d33a9c0bb8ea8833b3abc0048eb0833706145da819d06fe066c5c9418583d20e5c0d68184872f0dfc5c841ad96f606b451c809716f90e2652283891a560bd46944389948234a43d18d2a870f023c52188ef1471093665b824d19710e0e52382b5054e270a1bfcb89014a2e2a1becbe317ca19dc33a815086f705440b1814e86d7000418a82dd05a90d9e4bd8aed12e90d7e30185710ad10d6643585cb0b810d461cb8a3e8687390c2528e4486830e641c7814e867f04d4112433d948e270c57989ca86772904129814f009e0a9219cc66302a10cde21283f2866328fc1a7804308ee11bc04e8075029d0cb6048814e865718dc51c43298e8e0332193c7d90fbe053202dc05b14790c9621d84710647126c24e814e862329041b4836d14da0b0451d43099136290a112c22f044d01ce10f822500e60c1e118814e860b07f453882008607137451f4301893a049423a42ff892a2a2424742fd9222248452942fb82a2001413142f98cf219ec52942f78db21b7c52942a790f60a9a176ce851d0e278c52142e991622912173c36714810b966368c8285c332dc11a8cb8859f248c47140238046010401282ce85bf)) (q (ReplayFast.packedGroup 6 0x60421642238302151c2a182231b3511a60c0854708d117ce0c0854708ce333a10ac54703020852105c5470302082a0f7c547030207ba0bcc547030205e21ccc54703020e6465644c78016131a1d1c1e907450b460f482d0896307a4258439b83d20e6a277c5a109dd13b62d084ec84730cb411c424f865a37d412745f18b4238822f7c5a11c4517b6304860d039d04ee09d8416897712ec18189768bbb05ac0b7814a8bb704f411345d985c2330a2eac72d0e5605422e8c86910d605322e7cd7f06f636022c2c8ef0b09171e51f80310a51171617a84308b830c5418c814a8b7f291c37b89f307c116f62f182e88b7709fc13845b997ca19a45f145058a0a05343c689508b6f15c43a986c48b6b06042a38c55042916ce1b9837514a116c63ee85af9236238a2d6c25305e20db22d5ca39019629c406745658aca29122c4c5890ada04fa101c08f0462080a2d4ca3d027a06ba2d3cd531ab9169636c8c668b3736246c583b91aa61292261c16d095e0b142ce400b8a8e130c2d28c530b46166c00545a583be002a2d1c1bd1881168670d852b1c39151e603812b181107a62a38a3c830306041a781e8865b0cb451f459f856e28e22cecea50339166e0c7818a8b33019403180cc89fb13f427889768b2f05c40b989748b2b2f940798be28283185430c814c825b050409684308787030405f83c281b70f2406d83c28b27291c4f983cc8b2319943338a528b0b175c184458395960b6a024c023009200b222cc5e508b116060b8826a8aff0c0c0c489768afb28f402b8a3d09f604f40b781a6856f24245214143947617ac15b4083813e020a004c9ef001104461fd8143086204440a8457b814a087a2bcca4513e617ac1fd41cb98ce072c63441ad996e1c9465c417d98aa0e7a0bcc17d02f206b22bacd890ae735746b9456f98ce1b5463441bd98ce06f463442df85be29122b5c51d079915a62478aa90925159e34786d50d95159646085e107f9158e04782410775158604483ba8abf323c64b42c383120b0a2aeccb70e4e32e2004c9a10011156e27e8a3c88330c8418e814a84b3290420c8ae704b11566345814c8a8b38dc15d84f31c7639242a2454f8a9e29122a1cd1905d6346a24cc4990a85155e218811107f50b0e34482c283932f945f1810f8212043c0a74169839205a22aacdc91bbd020e04184128aa7377c6f7455182e209aa0a1ca41148a1e7c21881430835153e2a7826d07f9153e5228ad10bc614f207bc6c501ee1b2a2a6c985131e294a2a5c18912e915267178e3b1c91151e73384fd1cd115161d1839b02da12bc10482c50439150e24b8a5087eb0fd455783f08a83325c655453f8b9a0f1a29eca4504da05443cf8430878b17241e34207878a2b3c103453b8bce0f1a29cc27b04e114de428884d14a50f8e4d083e28a6b25140e7817b027d14ce35986af029914c621e843b029514ae4a48a468a530d24552834c8a4b28e42e986610505148e3a185218d6a1cf228fc27f04ed067e0cf8a388a2b28e41478089019104de09b84168a2706d40dc814e8a230a140ac82768a1b1ad41d5450b948e277449d83ca8a0f184c1e345059282250c0a645038f42114a260c8f114850bae1758a3e8457387c6fd822a895b36ac6e044a99b0a366a252cd591add0e866ac8d74873b0e841ce44a3997a333a250ccbd19a912261cc8ca68907324c653447d992632b210ac2151905060e0c18c5e88d7311462f4469830631621cfcc4518b10e261c484ad1bd10e261c484a91bb10e261c484a51b850e261c484a31b590e2611184a11b39088e10784891b0d083e0f0839f1ae107861c481e1041e088c69043898712356a0f0c46903c2120c673446988ce11f46684467885a11ac65f442d873211a465443998732119c64a4399842a10b4642421584160854637420b8306082c62d418383de060c623437b8732212c429838f06f50af643a85c902ba1bcc2f382bc872f288c3d442ed9446165a128ca210cfd05f60be84c0835b05f45ea81ad072e2faa0f7c17d03de09445eb42d185a20bb2258c2d109610e8e1d184b08a03390472744f79c823932279ce3f1c9913be7128e3489db389471944eb9be6093a273cdcd1bc913966e78de289c737346f144e19b4636e226fcd7b1b2113766be8d9089b335f46c944d5843235920e8ccdb03a1134666e81d0899f32d466344cd9966331a264ccb51991131e6458c9e8017002c63d44c3801631e2260cbd503dd05f6260817d175913065d48bc0833b3a7c0ce421d9d3a0672109ce9f1d45082674e8ea28317062c63141df83163182005c18b001631920c7c1df1891062e2608209043a084c0c7818b182513060ef8c4c8967077c625419d9d4206720b6ce9302d90bb674182ec89633a0417643bd9cfe0ef2257ce7d07790b4672d82d087473964168439b9caa0e8a1bfce5306fd093e700824e847337fc11c42c99bfa0b241cd8e0885930b2470a44ad9baa12a66df84a59b52128e6cc84a19b0612266b6839f8712355a10ccd270431085e69282168423348c108439d9a3e083a1c4c223073a0e7c68e83891a590e7e1cf8d3a873b0e746a441d199da0742102cceb0409078e67481e2874333940f042238906088c1d08ce319de33ca1d0c3a11a01120e666847d997611ae65284699922119e640842d98d6085662b820b8306) (q (ReplayFast.packedGroup 6 0x1f5c3ee814c8edb128c1ce476b82520a3c101475b90c229123abc52f0aa11d3621283f28e9710941fb4749974e28ec5e88595041510ce52282e915ea10ca31ec14d0c7a114a348c69104b11cfe5d38a3b179e16e41054739860e08a239bcba703de160a388cc9919561c4239ac5f11aed152634b85488483094c12085b283fb049c0fe41ef83de05e42dc8bd08e67025c2174401883a10041f9458585d6161201ac03500960d2a398c02f004e0d2a332c2e3074a2a1423b40f981d603e433246ad87fe1ab21a0cd7f06823602396c1e31982334a395cd7f09563602394c077029d1c9e39383e08b0b161452141e38ce2078a0c0c67103010e76338839c840b19c410244d18ce213420e8c67103a1083e338820e844719c4111472795ba0f4232bc6070cad1c96029802c8e4709f413b4293948e219c14947219476016406e471f948e21bc1f047198c0a1d1439e4717824e127423a455f99860ec41db855e8dbb319c36e8c688e2b29143cf88bd05b11c4e6bf88531b011c461708cc08e1f159429e470d8e821d2452946358c6a290a385c00502a11c2611782008e0708040fe8295012e113a380c07508ed18d631a82548ccf02843334633827a18ca378c233045a2942339c0a10ce5047e2ef811e8dd708bc09a82268dc71bc4379814c8dc3290427d805906c51b6e51c827f0db328e407583688daf291c35783e08a4b28f40b8829a865728e41958ac30a4919c6670829519bd062e0c58c5518b919be337867102a11b4e51c827f0bf11b3e3d0858f0299036e2f580da8cdb0bbc214461785ea0bcc22846138c26185c0a641bb948201642128362836f06ec0db8a508177172c1e3406d948a0fec578843280d301a4036866d01751b264be8adb12e51b0e0148045035110362068a3e8a431d8c30285208d7b181439e46b385820fca17ac2f514891abe43b8a4488c302ac23046ad881229422f7c12708d90cae51c85d30cc20caa230c18908c1152e3f187e50569151e4ee84ee899f262c2a544c9899e132465b8cb9195e2a7c65145438fca25d2277ca4707962b7c1e844ed8c26185c0e743898242116a164cbcf174e05e2127c24f0591084612784ec83c7078c10841df83be31d20c5c18b18ed0b262f784ee845717bc71842198592375c6f641818456150c0c085470711085e10b85430432359a355c2171ac517c610b8d6085930b242f842399be208e20c6c34f03190a5614a875b147114164ee85048a7f02b429f46a98162251419382eb08a515fe265857e8d4f14bc13f817104ed176e4f9851d0bb5173626583030d6a0d9a2a2c6ed0b9a141a255c84b0682214c2a243439c8639141a184aa80132494004409d8122027424645298a5228fa352c17f0e7209aa0edc2eb03b516962d28c6888d712cc23542a98b9617a415446a39476028407146a18fca1f8c0a6469f89ae134c528469d93c20f32222c9f30799110e221844502951a6e37783ca8d33277452342d985b2291234bcdef04711a461938a408d1b14741e84297948e251c14b468b82de1a2602b802c8d0f0a0413c8a508d0b291c3f281cf07c1164e2c98a468d0724ec4ee83d08b2721844f086e90b251a06522886113e60ff233fc34f068d19ee4308a468cf315c402e440393d2100a0ffc27f03fd0cb619684ec872735546ae435187260d445284675948a0ed4521405b80b628f2339ca3b01c629b40ca466d80c6019c0ff43699472023c1b4466b9bb617c46f582c8858f319c17b8c68839b319c0e68c6880e328ec02c82c680db01b403881fe8cd301fc0a5406980d201bc0ff4667803e005c039466594720a0c561832a8cbf1d8c39e465d803e00745f28be3039203e451c85b91475196e4f384028aa737242a9823886a335fc1a88d80872736046bf8393147d19666bf8ab31b0118de51e81710c6d195e491865591de238a329c5dd04d503ce07986751471193e24e81350ad114fe12f853e86370c6c51f41078932041c08683228c9707ec03582008c9332ac660458394722eec2c14549873617bc2a44645806e19060dc81908b0b27842c24307845e0c1a04ac48b012a124a31ec86d10e20532312c031068d15762b8813e835b06b42ae8150895712ac52845d5996e175465c429f8c4a0a7a31dcddf1c9237bc71d82390c7317bc717463789ea069a31ac5d302a118ce278848a8c6313c4249462f8c3e18740a6462d814a0fea314c26d1489189e37b89f3139d013e02780e0833f1d142eb844e812f025c0cf46018c0228f2312c8c31489188601c85aa8c2b016451d460d851e07ea1c2c38514a1180e01c814e800f03bc0034601809a069a2ffc1d300ca03722fecd691b16355425245fb948e1474522886f079917e6064806901950ce633083388bef03bc0788a5080bb1a4c4c586c480b7017402d8a408b3b38dc27983a302da38ec724839b095e0b142ce45f589360b8c23645a180de01a40fc42f58f460bd4520458382f207bc2ca8bce8a8b05940a844eb9486160c21741e983d21512196c32d09d508ae2d0832d04550dfe0f4837e85930cb416444b38a8e12ca1cec543073907862a38543030207846ba42118a860842233c5470302119c66a42178a86085a26ac54309a9077e2a381de831f151c0c741838302151c0c1418b8a8e062a107c5470a86060410744898a8e0604244442d8a8e) (ReplayFast.packedGroup 6 0x52a122c249048a053a418c17d082b168c3e940f181e210520d9c1330365034604780d0905b1a844714069811e01a2415c1bf080d209e2c4814c904b179c1fd4823852a1d1c06447bd827a087a324cc970c921ef20bec46b02fa1e220c3c763030d208617a83fa8ce728ec0758672903b04cc24e8568903708bc09383048c4f24ec31341c5837e07140a746a3947603ac351420599820812176c52b12e5076617681d8847f08fc20343c394761d8c1e1474994722eec3a448199b1a13821dbc76d076e1eea40bc40b07e120562f583fc8fd329046b583b90fd10676160868082db05b40ce466f87fa2b9c17441e3894219bc0f142cf8c360b3a11ccddb0471203e3558d76900f377411c421d97ca0be45f14209841208721e1ca3b0bd6249c1e186128b7b2b9c2de4503927a140a402c179073d1c666c6878a8dcb028c20945d58112034a1bfc6e50e310b463e7878f0e2612942ea876c858b38b471c8e4b07360b440b6819d058a0dfc15d8e468fcf323c64b847d0fcd200e6e58dde8f77323c21682e10ed90f8e4fb83e28723230421a438b8de20e441c544eb8a2e13aa120c241047e16ca3cfc01f00e702840394635816e02cc31a47878c121e7a290c22b1c760aec72485010f7513463a38520871310f41c4421789a2085a0e8c1d1042d135626884d48427074426a416d82da084a104c16d041113863c384e08fe31e1c6da478b8f0e36ca0efc1df0f15062e0c5878a840b3364102478998e61e22194c29506511de63f88a468cc7198c51c46e790ce011a281c85f0a051aa63bc8a468c2b246c52082c1123e18541734461814e118229fc0a70a7d172605786a889471724373418d825606320eec2f503b90e76251839c8a9337242a448018f061eca027ca3b01da013a3ffc08908c908f65f28be3047a07223fecdbb0aa51fee6ef8dbb1b9100ce18c80328cb7241c32d472382b21c8a0adc15b02ae052a2f9c5f3073900ce0ad8032896b12d472147c1843e019c113473199821282388c7c10e2100d6398803501c10e2e1c583068ff336ec6e2446782ca09b20f1c46703c5067e0cf8a388fef09f413a47f58c16183c0a644378bc210da3f9c2e508f90cde18783368947122417084a28fe327641e8479791de181c3cb478f9b161e3a3f7ca47039e1a6a0f4c63903d11fb6295869a8fd7144c0d547c18cde33022bac5750f811f5e2718dc90fad03fe5f280ff17c51f2e5f28be30f9607223dcc1010f7119be1db8ca287671fac1ce423d800a19ba11dccb71972175411e823b0765076602d81d88fd70ef425146719aaa28fc5208d6b077212a232ccd7f1b021c4c33840e581ca113a2fec78f0cb217f23f4cd730f9d1f9e1708cc08217042c08347e1860611ca3eec945056a11640e747d79bbe0cb434b86390b391f5666b82048fa731c43c4447f92ee2be44b9447988fe11e42394547948e24ec2a347d186361eba3e7cd890f1d1f3652389e10de60f2a3e5c1650cdd0e2e1c586f08f9336bc6e2430b86e20c2a25ac4b51c891f1e3098a3a8f8b0b9464c43bd85ca120a162c3bd05891f0e6c487c18f1e36ba2cdc59b0f1d06b6123800503591efe002837c8f7b334c0f147bb873612c23dcc10314a11ede2878a5082c314241198160896f15d43c744b5896a12dc0a746138c2605342c3c58f027d0bb617685868f6b09fc13b47b3829a15162f385448f630ee46a944a9894a12a23d7ca3f08160d1a34dca4713c21a6a17ec26f05f91eb60e7833c8f5702840a744178242105a3d4c9d30799198e2bb866304cd1e961af814c8a431bdc290435f82a60d7a387ca45124e1c3a2deca45118216f23cfc6f50f3d189620586248507138c19640e581ca0a0a3d1c41f07fe0fca2bacd6b148228fc6aa83b90ae91e7e2f480ba8f370adc47783f28a071e34281459b9ad629046af8d730b35130e42e84c2845b08b411442fd85fa238a22cc5cb08b11e6628e83d0848f32dc1238cb88f2f1a843cac91f11c5058e0b181508f2704d4203479192d60f2a32bc1290761011e3ed86568047008c02346e78dce1162338c84b02a117665f1865d006a053a257c4af05890ec628b89dd08dd06061d88ba718fa06022cec5d90b3916d663e8ba70b6907a62ec81e889530ec425441e198fa2e9c33881e088cf2e9c63e846689c30ec427042cb87620b2a0c1cba7030512265d38c7d091110b65d38c7d085911a65d384688be72e9c63e85f2842b2e9c63e821484172e9c1054179974e05e2172cc7d05c90e6663e8ba70731131e63e84c6801731f40058c8b194105b62ec816c858b1764162478f8762367a3c5cc7d19111e2663e8c868f0f0ec46d047858a2e0f2a261c7db09851e0e52089270b1e1142023c047005916be21283ee806700cc39244c391de18442d742238c221cf2107cc7d07622e9c10784a90ee6088a258c5d90962130a3c0c98b0d6a25d23bfc9dd14851df652388670a151dee2ad84f112e5128625081e28ef31bf44a386d68eef0c0c4ba47758ec61b9429147739ad219646b545d99d1a147474743b19486365452288651b2d092e65883b0823b0bd408e81dc848f092c123814e82bf057c51e45598ae215622c1cca3195e176223bc40b07e111ce23b8a8508e50b2618383ba83df2e9c164874b0b062ee40f7474b88161d2a2a4cddf0a911dc631c8e3a8edf)))) (q (q (ReplayFast.packedGroup 6 0x233e51d8059102901e603c8304859b013416641e78a36079a466c01f002e09fc183808f0775221651e84fb027a1bec02c8884919700fc01e86c481bf037c22847e9837a28f22fec7e90bfa1f3a464c6af148d1e3e4a28366894b1f3c3c7877309491bee51e805909f6228a22cc6fb08b1067e51c8611033d231e4f982b507c1231614a874304e103ce5f28be30cba03cc3954637947a016431b469d948e218434e41a7910a069a3d8cd6b1482136426f87b10be10d7e4a281cf128e0d7a41dc51d13e620ea3a6c40b061e1d3245ec15904e922e62c98a448f5327b43d448b78332315445b45818a5e1602438ca41084a21c245bcc67114122d637f85069167157c3ea48b1846a089a432c8c110c922be20883f4914b029415940dd9476229443c80dc915b0bc424d834889bb21bc52240d9827a199c375821f01b21eca26cc4d909ba1dcc6bb48ab8e6e0e7a454c2f1048d229e09e8824914b016421280dc914728f409e81a68cab217432a48a198ba1f4a44fc1790e6e2f443038bba913b1f94230475b8eb61e621dfc0cb01320efa44dc27f04e122663328306912f32bc66145338a6620f20b1c6dd02c5225609e821f0a3a0f82438ca4105e61b82412c8251479037e06f841a84471ad4111482589f6069a3dfc87110491dde29584b90eed1ece520825309f61ecc2d645d384a60bc40c244378ba610da27fc4ff03cd1c7e02d855b034d128624482e10941081e1038a3a898b13145234291845e0a42384c1270e11198635a86bc8c83073c38f453b8cba15bc3df809a887f251c0e782b10a750d2e20282b706960d3c12d843e886f19844608436807700ec32048938bce02ea280c2f506910eb609e83ac82771f9409f4121824204ea168c38f147d0b1628082c4853735cc3e782d11b0105d651e817500a60a6a110ca3b124e061a008c031002101be51d85eb123e1d8c30d83c880cb0194037822082c715bc0b1809a912328f427c813d0d85197e37b865e911f05fc35a8274877f17e41df852882ef0a240bb463d829a1e8431e44c592761312337c66f14891ff63fe8638898b277c1e541b5839e291a0c8c317098904960da8125032116b62d6814e907f15b42c5813e86f329142ed83fa820f28fc228883f027e0de408342d18f9e0b444258d7e8f2f1a3c36a86cc82270a5414281128b7b29142f188c113e621842de86808a071f6428146898092052a31ac27f040510be38b8aa5109d02de52180b3016e09b4430842e83d707ac52341df83be319c0c5818f18822a5463441d7947200fc0eb41e383c61f9a309c85d0f2d0e660bd8612858702b41614215842a0e62008c0110d11061e0c38a3a86ff1d8c1bf43f9817218d21e5ca4707f22bdc1e5481f939a291a3acc31b103d117e186845e8cb71d6432d478790c61e1a2a2c8630a89223600d80170135216e010801d01350f0e1e1814c83d338a40f445c386da00bc1b143c78b860f1a039c6eb0f2a01cc19d467f90b6291a22ac12d02a1112e22a844b0cfd20e62ad897a8e5320e452341af835e222439442a394820a8c537836c8d2b0a543a38270869312545458490847b01ac0318220838708bc0da840682ab08bc0aa410b977628e45e78a3b05ca16d46338c690ade070c11e4107869e0d22082c10702160414191405d8ea601722ffca3b084a01642ff42c38d2a0b0a445c2f5091922260d7802b034d221654681a890ef290427d805910ee1b823c0c93b0f01207e17a881f06c52206052825c8a4339ec290445f85e6117a428c52b06d504de0b58121026d20ce1fe883305d119b6428814e85af0b5c336429d829e0b8c14e487b947200e407680ca8c5b291448d82d8871b18b40ca438b845e08c41c5838d072a053a43cc05b08a121de55583648d13177434441b7947a05640db4831896628f462a8c5d1061157e64b85831962157a0e1c1c314791e4e0a783070f2521d603083ee8c270c9c309471198ce026c0cb85fe87331cdc2598c5d0fa632641cc87110fcd12c61cd84b090db262c4ba4721947610943904869814a0ff20f1c42d03c517ce65185f290cb249c2f088b8902b28ec05180dc85b70bac16d459f8342074a1e3c5df078d1046208859e854f291c15383ca8397291448f88148137319c6348a3d0396026a42fc0a50c9a037242dc6f707c1216629882fe90af149c2968a5090ab09fc1384853977628e451d8bd10b2a1eea290ce370a411f9e39b84b318ba1f4c1cf82e50fce323c21682e109411e5600b801900360cea18fc31f0f29214619182f10929213e093849d08e1212602a81a880d3206c034479589ea10e451f84cb09891836094860c87e30adc1f8470190ba1e52237c70108dd211e173809106c521162ed8a449087186c3ba4841948e0f442ed483d8ec61bdc35e483b8146087a41cc2b9079520de28c8226906b0b2c271465b9332196a1c2c37504b509061b8837704810e06178837106dd0936178848c836f06dc0d74243996e32e4126824704860e041c242458ade1b740a84241848a0902419c2f50621159e2b381a88527291c377829280d30c1c034814e8d7b1d1c35e4445948e1bdc222410d860e04343784631827a18c2262c1710a5e131204dc1c3029d023604d808c8f670144173408d811a123234eca470dde1a72341c683148d08de11b85b284bf097c3d9424980c2) (ReplayFast.packedGroup 6 0x27841e585ed0a4a394462a8651188220144a2800b044631743f8863d099235542c184d5114e130c6f38ca310c21a741da85d71b4a131473d8a3f1b760f046b4823b027a14743a2816b107621143de85c104c202941f883c50ab108ee0d582d100a907a626d8129021604f40ac88170fd501563c58cab0be21cd416581e90e3235fc389805504750b463da8476847731046518dbb0cea08ec0f487190e4e35fc6c080f31aba0b44425873102c612243dac7b51771229e52288a70b26290a158c1cf0561229e02d8a45147e29045238a430d3a278443082970a3a0f2c27d813d114e1fb42f6829905e609a42ee821f02ba01842378613078122be40e866c902f28ec050806503290fc640b83f08c7f239c2598caa8a7715bc1be444f9aba23ca1f8c3f1089d11de3e2853b09650f0618788af0b5e11dc1e0863f1475097e2c7825e91d31f1447448f58f8a1fca3bacc970ee919465e88651179d23ce37a872691e3267c4c28976871f35fc6c080f309120e3c475c84b02c512c627987190961229651d80a101d606523cfc307108912fe00b879e859b006c00c8a3b04c60b320afc52b02be12fc4b944b98a5612e418183668f13132c18186b512e919261918788813b02744e746298c5222921d9cca305c20eca31dc2e10c9112c66e4863b096123a665588e785c21cb2470c5fd147d234e27d8a3c8c5b291449385788823141c441862c841f22ac1de876d1ad2290425480f3041d0c26208830891a3357c1d048cf8ec609aa162c22b1c760b1206dc76301b50e0627d8059084a0e02463ca41061e10943d947ab8f561ce232cc659147e0ee45204341868228fa45cc81906ca1382459ca3f029e094c442c40b1109009651e8053004a228a44fc805077907f611781fc8ee728fc51c828f007a136c1df47278e321c9c1b2c7731ae5013e0c28aaf06c9010651d8425009d009e0208027035121c61838739014a0de2408cd810772204452045a98022052a0d3ca3f06e2233a015ca3d02e216a40158524802b156c51e813d009a069a009ca41002a004c20c8870913308c419188988f6f14243db4789887211ca235c46b0f12315445541f7948a17ac3d441f383e607dc064430186020a720d3c1a71479225e62a8804910b00e429447518ea2294a435c7f305c21cb2431c18f094231045dc828f117920ce4558c4104fa22f2418ca3b179e16e423447f18fa6168c0bc47e9877a168c24145e182b21fda27ac55b09ea25ea1c8ca450bc20e42219ca4504da10ca2c1c5e50b051efe36a81aa8f532914493806c85a7294437882d286170b8c185447588ea2a94238478b99460b843baccab040905e60bc878918aa201239bc4b30f8a1fa4620424b898e092a0e8c5b50bca13242c181d08307088c0c147279b1e1e2a392cd8f0fe113866c784e08d5736343f844d98d56136237ac6ab1af117c62f884d88c9b17c46bc41df83be326a31ec1df1939002e0ef800a8317062c64d45e5831632722dac18b001511f62da847c890716d424144b38b6a3262235c73708d5128639b84b282f305e42354215842a12822d6c5ad14810e36197838c8a1b231c52345078ede18f20f1c21503c513fe337883286271ea4523401186260042161c0b1058504660ab8118897b0c6c25e411f90c6047a26ec727148d11664358458899b179437a85068947291448f87be88c713b432f446181b23552216c5170ad5092e264824a83a31f540e8424b91660742085c52b12760e9206cc0d918aa077a06cc00b04960364647810b099a084c26a8ccb0c823274523883102f21cdc5e88bcf1776290c37786610c9a2784231835f07962912125cc9b0992084c26a8ccb0abe1904523824b09a22f440bc883082fb1f7c0be439f806205bc172c3190e49092e5dd87371061088e0bc84b283df24ec286410b991e042c521417d8b1e1182085c5931489036627f818f0316002c216889714820364187842d09fe063c0c58a3d18aa042c0be8179179e1d3413486fa821722e464e84d50496160c64c810b148e1bbc18781790e6e07bc5e88bbb0d5e22141bf84a30445042e1cf82e510b6227c35a8a470dde0c3c1bf8775021613b426e489f947619cc21287b2912f323c64d84c909aa157c0be81790e6e2f445dd8a4709a2190665182e1112d1376442874a844725140bd40d9885a13fc0c7818b11a610b427f818f0316036421684ff031e062c00588d1191e326c26484d50abe05f40bc873717a22eec2688a4681b3328c26682e109aa330c6578c9b193a323c0be8a470dde1cdc5dd874502f22f445208a3d04461934328889d061e291c3778737177605e45e8889f01b21374522851d078a1902469ca3b179e05e40be88b9193a13542af8583191e210a468ca450b26290a467c2e304b510b627f818f0316002c6658213099a132464d8c8f08591336651800b05c2133245cc00b193a13222f9c4db024913fe27f84b30316002c2f98c9d099213542c1855f191e22e452142b1856216fa442c6d713e629122f9c4ff1061154e13180d289ff29040bc8bcf110a3102216ca450b26290a09cc517103d02764308a44811b02740468344823304e408c43b7885a0eda0f4ce2909ca0cb42a981e8897b156c25e897688df28ec21288ce871b094c199846e8223037c08841d383a60b041c6442b885613fa1dbc3b70be5)) (q (ReplayFast.packedGroup 6 0x291442e8a410fb60b3c35a88f10c36148c3af876701be09ba0dcc6ef148d06c630d85230ebe1d9c13780df948e27ac34e40bf948602fc52285930d3a147409e87c0817f290c05f8041050502fe5218a450056217451d8293148e251414b862f1482246c3ed84c311c628fc20680bf01be0a1443d40df8056290c5228293148e251442e82970c5e290451f80bf007a130c3ed891b11c61034328852b03e6057a05fca430056291442e8a410fb60a4c5238945052e18bc48d88e311da23942068a3f1476130c34e851d0a561bbc2c987430d6a23c429182ad022a02fc19180ed007216aa05fca41027a124c17f855b05ea037c22880bf0d9a1a3c31487bc82bf136c18040158372013400a815f036106ce28981b3029d159e29585be818f19cc4568a3b00b21964191814f0a3a14641a481c105ea031a2a4c4f3094911f611e847c8a4b0b6c2568211100e0eba27bc5a31141060e0bc85a303050e8e3b883a2895f155425744e78a9207a2104c1e904111326245851b0931131e6aa85f089671e842bc42cd85b6371419682cd095f13cc34b84a5847a123e3b8847d82da0e8e72483a288ef138c2aa8415865a1a5c1d7c4f30ee208f4724820907470e6c0f442199bb60862115c22b09ed0e661158e3c870318e427b431d9b96378216dcdc909cd0b366e48de084bf16d42644259898e132211ece7b074507a673d84ae83b319cc29241ab8dda0c720bdc1590949051e0bc8476828b0c3c1c0410b821611f2090c43d024100460068010821711ac259402b8056098401584fb148e291452185fd0d3a21843f6851d075900ae09e810b148e2914520802b1486218414b869b0a8a0c9c4a2817b0732051c0a281590d8213f44444147948a15141af8a40828b28fc522810b148615145238861052e290434d8945073200fc0158285064e1a7428e87ed0bfa04f420583ad0bf2156c191848f100100ae6b48a410216291c3778e7b1bce19447148a4518821d0c35a818f14860ed42fe869d10c2278414b869b0fda151428e89eb13de0c9c276894506be1cf412f839918aa2eec3af803f147e355462e81d9115611842c18145111a116c0f484df0e6a20646d2871909ca0cb40a384f10055051e52283b5057638a472887fd0b39051651f840b0d6a29041d6855b09fa09642bf898f0a9a14dc0a2814705b60d1208fc6090925042e0858a3b023e01340dc81590355042e51f8a47148a290c34e851d10c21a6c08f8727027a28ec205803d09b604a40858159050a12940a78263047a034a08fc6a7023d000e27884390d6a1d0c09e8a3b148e1bbc522869d10c2278434d851d05321e441d7841512c218c417a849d04c614941918003059a013405280e105820aac2b3826c8a4b1a8c45282c110f1047e08f80410ce6290c141ca47148a21843da411f8e4e04f452386ef148a2904521869d10c21a6c28e811f0bda148c005858b063a029410f411f948a290c3288da517a2088c2da8c4102f2179426487270b06328c51d85951cf62eec3a481bd042e149408f888d18aa085208fc651148e29145218bd1147616543938c410d3a2eec73d874902f206f46d282230b0616d42f284c9023e36ec28e8d691ca204f471b8de71aaa0a0c3e0411f80421e7a07dcd810e562304239830312ee0c9c405811f01f60aaa216c493085a11d2141c675050514961da8de71b7614923daca450d3a1fb428e86588c7f2f446208179177618fa393ca450b26290a392c2ef02951c4e21c870b89e2064232cc4fb115d123e17a848e8307060c3e94651879e291231ec0a304b9182628e8821069117f652389f30d3914fe04f8738896b14c441d43218eca002218ec6090a7d09ce18e832100ed08d6139882c841f2f4451d8235041d067e51c88ef033d12c62978510850738a426a85f10e6a0b2c1418e29068212d425841918996064211bc23704a503562b786dd01a90d9635583650e4912265f2867717c50e76244839c8be70c5401e84db05ba1eba2c5c6b50bda15622aec4190d1115664a381cf064e1572292c2bb1c52394426c83f105961f5a262cd5f1ae617f2252c285007a17ca244c0bd016a1f2a11accb9046a32da05ac021003e0d02059c0b3016a196205ec0b9017a196222dc01700320d0220ac3cd0872147404a43f19aaa113a1e7ca470dde13120ecc41508d50356385809a817f035405f41d78a3a0bfa06dc0db147502fe05f81d903ad031e2fb81d2818b031c062873c878331042b7889e85a312946d742b7994623a2130ca3f061e0ddc44241bd8446160c0f481bd188212cc3c5423b81e61f3a0f4c7c50f15002e397800a80ef11bc0a540558f9e1c92005ca450e8a016c51f8a47114e290c2eb85930d3a278443082970a3a0f2c09e87ed0bda251412f8a3b03d2002c134821f102e06ac38f883b108a02941308077078a04ac34787ef064e15fc22d81530b16042c2e0814b04aa053c16e82b70085002e02d8a47148a290c2c989e1079617b42928e5118aa19446208805098a21843f6800b044631743f8863d099235542c184d5027a229c2618de70d3a14746518297076a369473d8a3f1b7628ec40b823b00aa28ec35a813d0a3a28fc0b7816b10761ef42ee85c1014a0b7403f83c509162164193855b064612ec01a83cf008501560d5882505a235a402a423b80b6291c5228a430b26) (q (ReplayFast.packedGroup 6 0x29145238861052e27842c9800302de13ec13083ad0bf61bcc350875b128a1b8c28c851b0a3a28fc187840b02d605cc29c8271051216cc294803f01ba0a24522891b09f605cc4ae88290226031c2ab81b90a79037625d825b05ba0b3c03b40cf87c6247c0dc80cf07ca0fac22f85dd01060c8c2d684670819033e5238861052e05040dc891f09f604f451f80030a7209c446282890b6614a401f813b00b606a40c2879704da1712035ca47148629142c98861016e290451f840b019e24ec71480031ad20aec71b83b51b7611846aa81711ca231040c78ccb00d6223422d84df18aa100c45082b70b0635743ea86f51ae622e43e784e3017e155410884f3047a05b40f4839b1c921dc411c8dc51b5e3692035ca47148629142c98861016e290451f840b019e24ec0b987db027a01ac2ad84bb01ba095c1f683e507d603ec3ed8a4702e6156c25d81a5148a164c4308a3f0816033c4a2829713c214742fd84870de61b8c1b585dd102a1b9c0dc81410e1e163c0b2813b007e0efa07dc899044d0376001889a80d7291452180b7148e164c4308a41147e102c067894502e205cc3ed88f1123604f44f083ad0a3a146c2fd86e301f6095c29383e500d6047c248840d014a0bd446088bb117e03744ae89a10362041c52982870d1e0a2c27b40fb8006226a067c7db027a291c4f0817302e21e641b3877b043e0c0c1d686c3147e00e4523802f05ba16142ee805f019d02de5228a430b260ed45238dbb147e11846aa800302e23944620818f1996379c05b83b904c203ec6b584df020a24ec71b8e29057613ec4568da50596138c19684f3047a05b40f4839b1c921dc434b85550e321cd43ea858302f22f3c00983070c7a1772082c0b704c229145218593148e21844f084fb075a14741e840fb816e098451f830f0816000c5228a430b26291c430816f02d6075409e84fb075a22b428d80fb04ae149c08885dd00ee0c5c39c828d014a0414493811e81f713ec09e853901f609c20eac0b704c229145218593148e278427d83ad0eb50446293840b05e6117c1a483dd00d503ee1f9840105120d8425840b7947e000c6f38a451486164c1da8dbb08c235540b88e51199629046b483cb057602dc446845b09be3154523893b1c5238dc620818f0806228415b87c50b0635743c586f5117235cc27187cf065a02fc25740b7948a290c2c98a47079604f44a38945148221844f08d55147e000c0b981711996132412b852d0a4e044452382bb127638a471b89471ad229042058de7148a164c65183b510c227846dd84611ca231040c782c1124e2b9c0358a3b17a21a8c2ca81790b061f5426387351b4a0b2c271832d09e608f40b681e9073639243b886970aaa0fc438c863f1b021cac2eb8813016e0fe417588110c4603ec3798558822304443ef83270dc605741e6856b0bba1f0419182ff05de1e7a088ca47079605cc5228a430b2624ec51f81110a3a176c1d6855b09762262088cda5000629145218593148e0f2c09e82bb127638a471b8d691482379c43089e11b7628fc2308d5502e239440b98c41031e332c1e681d50976044445b81990b06319c62a87d50806131c15b8899059635741f88229044e35cc16680a508f236bc1fe82dd0f9e23042ee872b00c2020a088ca47148627845228861079a07541e589450dc61324293852d04ae164c09e8a41147e102c08883dd00d6047c24880a505ea0372088ca47148627845228861079a075409e8a3f03b20b8c16e85dd01060c8c0a78111092107665238173148627845228861079a075425d83cb128a1b8c49d81d901060c8c23940dd8f060372035c323020a1a8c18b80cd0b3201ac114411182ca0bd408841d9948228fc0b585dd0b82214430b825b05ea163c2ab841b03b212aa0eaca470796251437184c904ae24ec51f840b02e6257438287070b6e1b1446586d303aa07cc19181f508e913de363856d0a791326001889a8797290451f840b148a290c2c98a4710c227840b98171027a0a5c3e684dd07961e641b3832706061b2410f855b05320eb417a80390d8600bc16e85c90bba1b8c41d805f147605f4067440d8922124c17a840c868b0fc416d832d09e608f40b6867509cd00be51f8039068a00bc42444b189920d220a4c4e302910e8e11e855502da1a5c1d1445183d205b2206c51d0861100e620880511562f4418b8bba81df03bc2d943e3948228ec0098076872714742bd40c7827a28ec0208059018e06a218bc2bd06bd0b3e0a082ce860316ac1b48602859f163c09d429389ee11aa142ce5107350a0e15b823101a906e635081b884f71d843b48a528373050441341b191da1d542014107874e1d3c14586ca817f0e4c1b2402b91720e4a001c0bf00060c7c52040039486291400185450056247c30d80bf10ba0a4c295869d147e14742658317081618cc17a87db0fde25b44b1858f020d05ee1b28149865a12ba001c0bf096202fc521831f0005037e3b283e2817f290c0158a45017e28fc06f803d09b6102c2a2885d050a05ec14b8613077e0fb428840df8372290c0158a4510ba02fc2a280df0fca1fba06fc6b50e8600ac05f861b1486037c522826110ba1fb414184fb147e0c3c421840b123e1c0432a81b1130a25dc0a486c7007e17e41d68529051209ec28d85190b65037e521802b017e037c3778a4681bf) (ReplayFast.packedGroup 6 0x181c14183d30e020f7c1f287e508be1a54038807386ee0dc409e83070e72089c28c82c5077609dc02f85dc80e32904027852900ae0d3c0a582af02ba025c0e7841307a2029444384fe80c728f452084fb147e06447288a3914860c3c5dc84a1191e062c620846b0abe0ee415d8d6b1c520d0c03885b900c60bd41788017048e054419a8a3d01ea14b42938a3f14820c3c6478e290576290c1da8a3909f606446dd807100c60bc400b824705ea054419582a500e6369451f8a41061e323c51e8a43076a28e427d81911b7601c403182f1002e0bd40a88e51177212840c58c4108d6157c1dc8d6b09a2332c12587d509be0b2c7148de709c60cb41dc82bb1aaa1cd438c85550d2e0e0411e8e37091d01ce520830f002e13ec1468073027a16b4191851902250cd65e7810b08c2081440782170f62206425b82a68657379c51c85b91ca22ee4250818b188211ac2af8a41077235ac1a18059179e042c2308da5040a203c1f882170f6220642728555065a1a5c1c0834481eb28e451e8a43147e2904038806305ea0bc4187801702a2379c1238dbb09f6064472883b507120fcc1ff84091b4a0cac5e78059054a0ccc19a832f0d1611cc1be832308f603a421580f509310cae51c85b917721284647818b188211ac2af8a41147e0ee415d8d6b1c520d0c0858461040a203c1f882170f62206427285551c6e10520a8c861123e0a0c09e8870802f005c00c87b280c728e451e8a43147e01c42dc8dbb148213ec0c88e51076a0c3c5dc84a1191e062c620846b0abe0ee415d8d6b1c520d0c43b85c306da0d8c5e7837100ae042c1238205042e1ec4230880f1032138c031809f1bce0cb46d283f10aaa1a5c1b04063948228fc1dc8bb90942323c0c58c4108d6157c1a18a3d09f60c3c2e1836d06e2091c51c8a4300e216e443b8bcf0216081410b87b11ad6118440788191b76064472883b5057638a42018a41147e0c3c5218a390f3628f427d836d06e2170c14c807110c2181c48f8283065604f409d83070e721a5411380a50cc6146409782c502a20b240b280630f65027e293852d04820dc41c4828307d6117c09e814b0e72089c139809f0a321274089c1270225100e6f38da5080511866208bb9147216e4085872d0e62332c24184d1194501c652084fb10c20c3c51c8a3b0e4217fc03880590f2a004c37080a50b5a0c8c15282f502ca04cc093842f06ea0dcc284850f103a147403682e903d609b42bb867708c214b442b82411055118651c869504ce1cec46d88750ca50b1613c82c4881b018c39c415782ae0482139c53f029d06ce520838909f628ec2ff8059084a06cc139884682d3125c2698168861b0e242ae418594820bcc1868184880735540ea44019482174c0a741d587e207521fcc4cb0c91058e0b183b287df152c34243cb991e310408582e10e590efe3e788e1016a02f40b187ba8733323c1cc43af84fa22f21ccc7f304ad0e365208425061e09ac19b83ef10ea1abc2ee83d100fe022c28b838d05450df652084250b5e21d433481ba854f0ed471b8de707721aac272832d09e60a9a1b0c381068b38dc252433b8f2a0c8c2f7833a8687062c12f42cf891a2ae424541d59aba15546b986970f9e1f240ea42a7847a05b46dd84e6836336c46e2831d03620ed40884283850602a415342cd94860594217826d09d50b1614085b2854f0aa4309428393e60aa430986f905050756272866b065a0752146c01d003e199c54587aa85132ee44188a38830306041624287903222e41dc85a6850711643d6415f8c96057a11bc6eb046d095e1708204846f199c1a0422b876a19ac2904229913209720eace2b03a90446714811083eb35a452084c50f9e03cc1db41f3871609720f3c1cf0a19040671b8dbb05b62ee419680cf0e620ef42348be517c619d408081030aaa1a5c0d241d9843a078a0eac399045611f20dcc37d090506c67148da71c6e36ec292411189ca084411c811080d7291c4f9806a834b38dc1a1854880d721841e64003800601ac0ac87f6822338dc71482bb075d01ae035852b1486291c0888a4510c2137409e8ab909f627843ad848d148e0bc4130879e8277108c29681e6822716cc11b882a822328fc523846100d610e472882bb1572290c4f0852b0eb604f40018d69148238dc620818f199629146dd8593076a218442084dd052e1f3408983270f82355451d8bcf0d92249c0bc855b0b06123462a87d505ea2014263873507221cac14188191aba138c6b987cf017e155409d8de7034a291c43082970f9a0c9c2818110834b38a410884f3047a05b40f4839b1c921dc411c8dc51b5e369209dc3b50d2e093c290866b1b8a36bc6d24111948e044409d4149901e00aa09dc86d0d6e291c4ef886d0d620a9a089c13d148e0e7c25a41118de6133a083c93b10d9041629786c880d7000c035845681f7182c32a40dd8c1e1952041cdbb10b615bc2e786750105033e6dd8344818f28ec5e88595021502de19386c90ab602540d740838e320522035c16f148a291c52189e1016e01ac27d88610b2604f414b8a3f02d605cc205830f04c20eb428e851b0eb614642fd89450de61b8c0678a4713c229142c9816f09f6218413083ad0bf61bcc3ad89450a36147451f830f115a04f414b816b02e6031c12b83eb0222177403b808303721c3c0b288b2818f))))) (q (q (q (ReplayFast.packedGroup 6 0x3a615d8bb90942323c1a18ccb0426062c620846b0abe1f542f882cb17a238a462a88ab009e033a072c7bb07420efa05cca45124e21cc259409f8a3a087a042c1ed03e211d2027cbb9009d01ce2ad82ec80e30bbc248404f879619746478bb9188211ac64b886b009e02e406a40638de220dc343406198822ee451c83c10371017e430891b055203740f3404f991e2ee4620846b192e28e41e5853b10d5009e2508c8f03163104235855f192e0e6410280d50cba042a00bca47147a005c52084fb004e1074211813d02c21c8c29381b6804f290451f80170252136c51e827d02b200ec187805f147a28e451f801704fa0564013804e80bf04f40aa87b3003e103416440578a4e0692027c4d104e9009e094815909b609f401d81b2802f291451f8a4117721284647818b188211ac2af83b914860aec6b58a3d1c520d0c51c80630872394407285b9004e14b4293801706e2090c0278de700be10945e7810b08c2081440782170f62206402b405f947228f45208a43147e03940138017009e36ec29383710a5a090c1208063087610e455c852b076a0c3c27d82bb1c52323c195836305ea121424082271482090443084d113e613bc16f8517053e0b1410083bb04ea049c2ee80850f65015e6dd83b51b4a07546aa404f86e20ddc43084fb11de181c48f83e502a2238c3ac8057013d005e01385270a5a28e45218a3f148228f403180e5087239444308bb90942323c0c58c4108d6157c64b83b909f60aec6b58e29068601846f380170582109420e8bcf009e27cc122404f8f160b8409e82170f6211844078819009e0bd4178848110e2089c0b486f0809f04f421c8ab90a560ed44308a41061e13ec027805700a214c403888c306160c1c39c82731082017c28b81fc80e336946dd84e3065a39441f885550d2e12340d2851d054e08b200bca39147a290c51f8a4101ca018c01384fb061e01846dd8439076a0aec7148c8f002e0b9c15188a9065501864308a41061e247c14183e5002e0a8c09e82f505e221c2013ca39148628fc5208a3d00c610ec07284391ca20e2429583b510c20c3c27d82bb1c52323c013837706e2091c03084d1050627cc277851700e22f3c02c84250dc209ac19b879b05ea05bc199832f0af20b7c1be833b0c8e221c07c80e880e336ec51c85b9177212840c58c4108d6157c52083b91ad60d0c0858461040a203c10b87b11032100a030c4fb00e604ea013ca43147e290451e806308760394430830f09f601c417a82f1090a120407a82c1084615e40cd821f044e21c4119816903461ab4013806107e903d603180711c6e290417882f5147228f427d8a43147e0c3c6dd80e50b7210e472883b517721284647818b188211ac2af83b9057635ac7148343002e0b9c123815100b2379c5e78da502161184102880f07e2085c3d8881908ed01c651e8a4109f6290c51f830f00c610ec07284391ca20e2455c852b17721284647818b188211ac2af8c9703760c440278bcf00b6015c298815d01ea290427d804f00b60db451c886111de0f4c1ef889d0d2a04f4038851d091903d66f38da501ea218451c84d10bd627cc2bc84ef0d02050c138833d13a622ec443887f0ec21da414a86a5055e15344ba85710236079a07ac78b0225039651e8a4300c62ae42958a3f10c2290418784fb14761c842ff80590f2a109437080a50b5a0a9417a84850902049c1ba837301ca14b429382411082101c28b81bf10ae0a7c17485da81cb28fc520830f14761e542128a3d09f6290c031843b0bfe16b40b286e109020bd402c82a50e4202942958a3910c21e6c21580730ace27cc277838d05d20fec21988db0d2a221c0724063947a290c51f8861148213ec03182c1084a10742118a3b01ea0bd417883530af204f443881690322149c378888106f1064651e8a4101ea290c43082f100c6109451d82c105ea15e451f813d10e213ec1a98c8f177231042358c970942062c2af878b179e0644728830f004e379c6d2811283471774186411394860ed464782e108c2044a013c3d3004e14a207acc411772323c51c8a4100c6109451d85b9179e042c2118dbb147a290c51f83b50942062c235855f077235ac1a180f51bce068c293827906e2090c2308205101e085c3d888191b4a38a427d81911ca20ee415d81d51aa909e65218a3f148228f4031842503460f7422f80f509f60a6416081911ca20e2415d8e29009e015c028814b048a04f413c42a7814a13fa13cc8ad069212741394245947228ec2dc8bcf17721284647818b188211ac2af84d119961f541e58a3909a2332c2f58a4107722ee4250818b08d6157c1a182170f6235ac4078819179e16e44308565025e091462a83b70b360a9a0d1cc411772323c51c8a4100c6109451d85b9179e042c250818b08d6157c51f81a306ee0dc4123820508c203d46f38a3d09f606447288a43076a369408941a3948228fc51e80f509f6013c6d28de700c610945e78a3b0846107416081911ca228e452183b517721284647818b188211ac2af8c97066a016c51d84d1028609c446782790502068c24c8490866b1e2c1708461022736ec5208a3f07722ee42508c8f03163104235855f0686085c3d88d6b101e206427182bb1c520fc42aa8e37082903d651e8a4109f60a6403184251476108c51c8a43147e21841c4830f11de) (ReplayFast.packedGroup 6 0x328c65582e1057628fc51c8bd11c520cf428e879f13d627bc11b8145043a35a424187350e6220640ea8da4806b28e45218043002e001421c8a3d147629142618de710c235545dc84a1191e0d0c0c58c4108d6157c26a8c970f1617c409e852b0d6a0d9c4c2898f1ca210ec1c482bb17a228fc7148077096a35a419e881f1b4a1cd439789d3059638dc0418c550012076406740059472005c0218a43147a28ec6aa8bb90942323c1a1818b188211ac2af84d5192e2f4451f8e2905760e243858e51148a36ec26183b51bce001418785c11ad238dc01a8a3d1472005c51f804314860e2400285c102ba1c2c35a831b11e2291443087470dee0c8402485ed039e162c39e857100b61d740428266809316fc522403599461e2c170813d014632ac2f8873504ca3694148825d045a146c165823109c6033c1a0832d0e621c64241855517ca2f8c20a86970206015a002ca391486010c00b8a3d147e29142618de7076a21846dd86b50e8e310451d8d55016200d44a285ed1c6e0124002815302de014c0e782b900460d6439e828d0646029442f847304ba109c20f84d309ae1bc2002ca39147a28ec5218017008628fc05880351aaa31045228dbb10c20ed42618de71c6e01244a38945027a0b846478bb908d6325c250818b0abe1e2c651870b1ca20aec714805f04d200142508343031611ac2af84d50be2325c6558de717a228ec07f84830e62357437a88b909c60cb4279823d02da07a41cd8e490ee21a5c2aa844f1b490016146832308e60c0c00286ff0b160c9c38f857e800b28f452180b1027a2914430838914760a3419180050a2e07ac2b5879f10761c9417f4005947228f400b8a3f0086290c51d80b1051a0c8c3a386b5006a17b45dc8d55188236ec52284c3076a328c647846b192e12840c5855f0f1621846f38e370092017c293852d068613542f88cab027a0b843858e5105762f44714842f08e21eac1a0812b000a05143628d690ae21cd40e78c5510320f1c03080d50e623694227810080bf38dc2508c8f0686062c235855f09aa17c464b8cab05c2379c3858e51057628ec5e88e291b4a0b2c27184150aaa113c398848317ca2f8c32e80f301fe1c64191873508e635a426984d709f6196409d805e80932ee42508c8f0686062c235855f09aa325c3c585f1194632ac51e813d05c228fc3858e51057628ec5e88e2914720bac1718da50596138c19684f3047a05b40f4839b1c921dc434b8555089e1cc424180ff09120b343d540359aaa2ee42508c8f0686062c620846b0abe135464b80b10f1617c46518cab147a28e400b8a3f0086290c09e82e1148a130c6f383b51b761c2c72882bb14762f4471485cd006a28fc51e8a43016204f4522886114760b741718da5017e05bc02487ab0f3e037205fcd5517721284647834303163104235855f09aa325c3c585f1059628f451c8017147e010c521813d148a130c6f383b51b761c2c7288389057628ec5e88e2900ee052c6b480a30e72223422d80ff18aa078c0ea403588e6126c24e85d90f56120c22d80350e62369421282cb017d037609c842e8163290c51c8a3d002e28fc0218a450e161ad43a386f70f0e0c8405885ed128e073c2c5873d064e15c402d875d11e2021413340b180861bdc5218a4513e60cf2042ca4513e62184035831313b2294c17c83a7122a21a4073408185160e9a02fc5190f71010e51e85e10085013e52284ef0a1a1f643d0845311060b62021c0431c6e35546f38a3d0b0239446d280e88087013c293852d147628f451c8a43002e28fc3ed886707ca0fac1f683d9148a246c06e80fb039e04142ad8043148a246c3ed80dd01f6073c433805f09de02c43d084108087010c21d8085027a28ec40a80a30102013412e873907160794171888f09721012042c5310bba009417240438ab628ec042813d0b2e0c0c0218a3b102a028c02682288087177416e836b05ae010c07a40859146014c09e855b071209d437d86010e3e0a3419183a9010a203437280e510e103d617a887081cb0b5c0a540bf9ad20752027ca431aaa042c51e85811ca2290c5dc84a1191e0d0c6aa8ccb0426062c620846b0abe1f542f88bd1147e005c5228dbb076a3154455804f1aba1bd445c80e51aba31046658a3b084a02fc6b48d7301f102fe52283b51b76332c2508c8f031611ac2af87d51aba1bd405f85550686084c2f888b90b0239440888dc51b5e3692072c0e5061e35a46b980f9017e15540888dc51b5e3692072ca43147a28fc00b87db148a0ed46dd8ccb17721284647818b188211ac2af87d517a228e451d858118aa22ac0278d55071209ac0b78da5089e15541a182130be2357437a88b902fe246c07d80dd039e0d9c1818e5101ca2ee42508c8f06863554665821303163104235855f0faa17c45e88a39002e28ec51e8581148628fc3ed8a4518aa22ac0278d5d0dea22e4135891b01f603740e78dbb02de39441c482bb05d60b7417185071b4a01dc38880b1089e35a402f8d73194607d410781b081cb04446e28daf01ea31046658bd11aaa126c24e87110bb2039207ac473087601dc6b48d7301e9042e6d28a3d1b7629141da8bb90942323c1a18ccb0426062c620846b0abe1f542f882cb09c6379c2c08e51057638dc5e88e29082a1554227804f18aa22aa07ccc4117a228ec07ac23b077d)) (q (ReplayFast.packedGroup 6 0x1bd41a1821709b222e447984e51c6e011c6aa86711ad636ec01a40af9bce1a5c12787f9045501ae2978551147901762f08a3c80a7291c4f086e900d500ae51e802b19962ee42508a43148a164c0598c4108d607442c187d501ca131c5208a391946291c430829700ba0aec71489e1076a38dc51f87131ca2033c5e88dbb00a602bc03b8de71aaa315406b40539b7631047148d55148629145238861052e29041938a3913c2164c0678bd11ca204f46658bb9094211ac0e885830faa131c65182bb076a38dc62a80d71bce01dc000894509ba1e6442086c90f8209942ad85dd00a5035e6b48a41147e2ee451c88ab028e32ac47380b7101e138c6ae8d73065a037c279823d02da07a41cd8e490ee21a5c2aa8365071e1f3a067c13d148e0af418b817d064e1e64364814d0f7a156c000826501ae1774451402b99962ee42508a43148a164c0598c4108d607442c187d501ca131c6b48ca3148e218414b805d057638a471b8a3f147228ec5e7873f057a184c0a38de71aaa32ac39a88e7005628f43898e51019e3692072ca43148a164c0598c41148e218414b805d01ce35546d280e9148a291c5218861147228f405f80e50002004c03b8de681d3290c522859301663104523805d01ce35546d28a3910c20a5c15e86131bce03966658bb9094211ac0e885830faa17c416582bb1c52291452183b51c6e28fc51e8c55027a05144558dbb09c60cb427980e5089e0adc446885b0f55039e51f8ccb148629142c98bb9094202cc620846b0b061f540e88ca3148e218414b805d057638a41da8e37147228ec5e7873f0b720af430987371bce355465585f111ce357437a82871b4a113c272832d09e628f4072c2bb1c5238dc3898e511b760e8a06fc73500563574271829b02f502ce2f08a3c80ef23bc48d87db0fea238a02eca431472291406f805d1482291c430850b0166140c371405d9486037c5228a4710c2142c3798a3f061e28e42eb8a45148e218434989e1052e142c4c580b30dc614143c6849f0612291c03b893b0f3228f409e84fb10821f0402f81730926112c02e40b38ea602ca06fc5e11479037651e813d0c6d02fe51e86fb08de177203bca4713e61ba403b40bd830628f205bcd69029102ce35b86788163249406f4085977228e451d8bcf0b72120a02bcc55147a28e451d85b900ad01de523807707c1020e523837f057a1ae435d82b0808704c402140638502018a03bcafb079901861da8da51b5e200c6dd86971b8a093c1154053816e228c02984b480bf28f427d8889035e0c8c12640498ff20c72021c123038500d66d78dc5063a08e412784ad04320602002c005148d008e35a898f06cd005e155839305bd00165218a45076a21846dd8035002e28e40028a3d147e1b9c2dc8d551c522ee42508c8f0686062c0be84d11946190462a82e1027a13541498c970f1632ac2f88049004638dc02f8061016a010c00e827280c3018439a864d1ad2357439880570146051439c4061991e38a451e8017147e28e40028a430e261b9c01a8dbb148a0ed42688bb90942062c3208c550526325c3c58d55068613542f88e371bce394415d881909c60cb4279823d02da07a41cd8e490ee21a5c2aa87191b49015e5dc805680bf1c4c6518bb9094231541498c97195604f46f38e5105763554446845b00be116c6518bb909420a4c64b8cab1ca20aec6aa855b09f61b246b487d90e6a0ae440c8da5112a075405180570e61017e444815904d2310445583bd0e62357437a88b909c610542aa87191b49015e5e782890fd1008e51c87130d6a29140248367130a263c2e684d10e8e05f443089270c0a0e242e0805700020b7415c88950cc202943b3875f074e19bc4f582ad0b2223f4011842080af0e2451c8713148a0124268813d02fa21844938e511aaa052c012857d1ad21cd471b8057003e1e7c43883e10f420ae202bca39148a0ed46dd86e71bce0aec71480431032138c19684f3047a05b40f4839b1c921dc434b85550e323692024c17d10c218144a2835f0572224a021ca4510c202d405983410f3e059438740359772128464783431aaa332c1098017147200145218a3d147e1c4c3738de71ca20aec714818b148a36ec1da80351946190417085e10faa31042f8846b192e32ac3968d5d0dea22e4271832d1c6e13cc11e816d03d20e6c72487710d2e15542278da4806b29144308927147205f422c80b913e617ac3ee8715056a06240a6866f013a0d9c16188bf1176276443f8887130a09b419c827b0aee110400487508067136c3324025871217742e08688804721341a54015991e1f3c47080b5017a058a002ca3f002e28f451d8043000a04a426d80230a562ae452180330a62057400a80230086290c29586f7067a27cc5224015827a028c522825d1076218419e81390dfa11b419382e3002a0c1a011ca450086001451f8a43147a28ec43084db02520e9413e81590076008c28b8445051a05540a740238252057a002c043147e290c002852b00460c6401a86f7067a27cc5224023800a10e400b852b00861ad41b38985131e394451c8a43188228ec51f8a3d00460014021852b14861bdc19e89f31489008e52284c31bce00d40b782e50046012437e86ff064e01cc0124049947a28ec52283b51aaa2ee42508c8f0686062c235855f09aa325c3c585f11b76) (q (ReplayFast.packedGroup 6 0x1cd402e8da48277147c296852702760c6c2e083e70d92022452184650ab604da09dca3f05c6026420280310716158429841379476046e493870f0722147444540f1947620541ed87fe812714ac082898b01be001413f888f06ce290452381070636233404d883918d2319c0e381cd10b6223406b84010b5a129c0cb841d0125035e520809b18d2319c0e381cd10b62234178813d080216b42468197083a1464049c85704ed00b60a38a4101be04140028a4701ae233406a809b04fe223c44686dd18d2319c36a81c7026e04ec0a4893b128e0c8c0a88a3f0cca024c0d084fd005a0c9c521815d0bbe09b40a5866f05de075a049c40b027a0eb4248851d0a361464048809302361a7c51d841f01e105461818665147d05261b383230606262c23982e3147d051e06f8005119a04c404d413b90c2290a098c4fb115903ee18180fb147d046e17a82df1182290a089c0df000a291c466809b04fe223c4c5893b09ea044c3bf8a4707a20bc414c4113948e218452140d7824629040a48a43024617ac5208a4701ae001413f86dd18d2319c36a886104da0b7c34082f50582046c27d8113148e21844dc813a8227044c2dd814706c60f5c1f380df071209fc0988089082608341dd4149947617fc04d81231482109402c814914820c3c51f414989f6211a0a3c19704e9046e52388610ef20f444e9811a8247291c06b86dd18d2319c36a81230286290a091ca4701ae001436e8c6918ce1b5442d81231485050e430870e827717ac52386dd04da0c4c4ec8681023731a408d8c6682631064523819d07ed048e43080e384da28ec2a7866f0582038a08ec86f148d046e48b892b05ed042e06b810a82271bdc06b83cc822309fc13a410b856a0f32082c6a70009040e06a85bd148500b618c803102de00b2080c7a103ed03fe52285eb03961acc1fe40fb861e069a07cc40f02ed03d647a825680eb01d4093847481c702942f182fb01c503ce52380dd0cfd03361708ca3191e088c0c58641019903a62af801281cf086c24840e58c3a187c0e786f701ba0cf452140df8006001206ec9f31489035e4f98a44819f1cd402e40cd82f21dd200ec021003a071411f40c39b4a017205fc14d0282161a05ec46b0a82000c6474079811e03ac066407580ea01e2042c8350109017641a871900b902de1ad835d0921000e0018a3c80d720d403540b3947e134c1c240af979e28ec65187c3073a0b4203bc79d072e047202fc835089e017619685550d2e015671b82bb00bd012602a805d009201da04ac64f0cd9018e47a88e68093155402483b500c502162aa80768107155c22a406b865a01aa03bc32d0d2e017a030c8d105a1017e3b8838100be0184228406b8aaa13cc34b805f0ee2018410440639b4e1f0a004c767001101766dd805c80c33924142405f9ca208f202ec4e105b5005e16c8016806b00d4520405783ce291a028c0bf1475011e1828702805717cc51f4015842e131a009c7d50496131a005c4e9072a05a2002cbb90942002c64783430316001400a8a45148e28e45218da513ba21841da8445194619041708a3d18aa0a4c64b8cab0f16085c0098a3b00ae1cc426c82cb0a161bf437f86130056379c52084b7063e0fc472884e500c1004e00a8a470016001452189dd148a21842228a3d027a28fc49d86b513161e644208013043e019c1178367118d004e51e84f102ea04f452383d10f32210441d8443012a004c1834035947a13ec1bb8051111206142ee401382e21802005ca3d148e004c51c80150dde291435a8a4310c2164c34e869b0a3a17b409e8523001609a410f85db0f82029402f81ab0ab22902009ca45002a291c01a8a390dde28f40238a4310c2014c4f0869b0ad617b409e85230016004c51c83c5014a087a009c58b1482004c05f4047948e005401a8a390e8a1bbc5228605057a19843218a4310c2099c2b887ee806b28e45218a45148e21841da8da500ba379c02382bb1c522ee451d85b9179e02f425080350b06328c2f2825f057a005430287450dde28fc51e8c55027a0a2434e869b037a147410b87ef1aaa1aec2f8873d0e461c4c45882cb001608943e08c411ca210dc2c580d5068235ac10a8dbb03a901765238a39148a28ec15e80150c0a21bc52188ef033e1c0406187ee808f29141e78014806b28e400a8a3b01062912015c5030f4900560158035147a35a45208a43148e00144ee8bb90942323c1a1818b148a21841da8ccb1472151c49d86830a06328c320879913de27ac170813d0bc21f5411287c11882085c26383410cb6262c2358c9719561cb405b880f002a14bc2a840159ca20d9c0bf86b104ea315403b88ab1bce35546ae8d73002a0d94272826b1b7614b42aa8697049e08ac6e28db109520ecc0e682c702ce018a01aca3f061e290c523802b000a277452288610a8e24ec3cc8035084a1bac25f80dd147a1bec3d98173075500d65228a43076a332c0158bb90942323c0c58005148e21842a386410faa0b846518bcf147228ec2dc80bd192e32ac396805d188202143b68d5f0dea0d0c10b84d91172369447984e500d6394439f89dd12761e6451f83b9147a315409e87c1116210dc06a81e1002a36bc40180af148a0ed45dc84a1191e062c0028a4710c2151c32087d505c2328c5e78a39147616e405e8c9719561cb4042876d1abe) (ReplayFast.packedGroup 6 0x1f9c2f483f100ae01ac060813b1bcd01b651e806d0d4e0012036ca3f01ce01f409785170116060c464884f01ba19fc0af8a41148a02c4521817502e60014714809d1b4a021c20580c518821ad46aa80d9011e037c647818f0316037433f815f1ad2290452283b51b761f6c1938de707e617a43c382c10cde01b45dd8887101211ac2668d810abe031c26f8257019d023e4bb88f106060d1c198840501d600fc04783290396043c040866f014a17a40ca805b0d220dec36885368307001442a412f800a16ec46480dd05420f3208bc9630dad043e36386cd060604ac0d040e7800a290c34c8a45119206e42dd409d813a039c00285ba81cf28f452180dd119202742978683057638a41f58de71c6e2f3c11181e5191e062c0168ccb148a0ed46d28dbb0bc231040bc855f0faa004c04283f100c6315440240db82260d22062c4db035501d60f28a3f00ea0dc412088b3011e07fa04ec0051476232404e80dd033902761508a45147617ac06e8a43119219fc1e6815f013a073c110866f0d9e221c266409d813a290427d8a3c813b290c15080dd013a01f452288c901160f3428b884f14761d8c13f807f010e0004073849b018a0b0449383630b86016c19182070212036c35a81b081b718ac08d8a3e818b037433f815f05420f3451d8763148a17ac0c1818701b606640978565079222ec443810f099a06ec36780c503ba18ac08b87a704a219f2073c0e7092906760ce867e83cf315406f8c8f03bd0796001800483c7000c002409d813a291a038c071148d03960728a468287050c52341038206291a085c10b148d07861f78a4681bb03745234107820e291a004c009148d07664388a46817302e45234017802e291a0ebc559148d07563c08a4683a31e7c52341cf8c5a291a0e6c35f148d072e2318a46838f07bc52341c3916a291a0dfc78f148d06f62998a46837710fc52341b98c4e291a0dbc379148d06ce2de8a468363197c52341af907a291a0d5c657148d06963ee8a4683471b9c52341a18762291a0cfc77f148d06762768a468337134452341998d02291a0c9c5c9148d06462e88a468313176c52341858bda291a0c1c579148d060629a8a4682ff0a64523417b93d6291a0bbc945148d05d64e98a4682e72764523417193de291a0b6c9bd148d05a637f8a4682c7219c52341619276291a0afc947148d051e37e8a46827709bc11a4137826235a46dd87350cea0172068c5a101a1048e13f80890191046e205830081d703ac076829c813b277449d809c8227000c4668322820b02440a740d78e361c741fd40d58572291a061c6a7147902a607686208127024c51e409b947e102c3b940938d4e0012039c089059101c60b88173020d00b60168a3c80cf1cd4061402d800a00b406f88cc805b0e2436e8a4318d2319c36a8a4504da019c0ae802d148e044c082800504fe223406a83230bbe01c443387db0cde0acc28e82f5027a0bfc039848c80e3290427d841901ae28fa033c02d148e290c4338113020a001406f86dd18d2319c36a888d00ce073c04983e907be0fac466851f013603540b781930332065c4238a450646052408d8070812700b40898105148e019c0e78a4310ce001436e8c6918ce1b544468a450246026c06a83890646024c3ed836702921dec181843b012204f43ff8136812722340028123064628fc13f8a4109f60c3c06b4091947e102c0a585c100620262033c09100ce044c082802d0a861f940a980ab0152024c002812318d21afc446809b064603ec0a88a410a6202fc0448413014628ea091c0df11990246082802d02261f9403389730ab631a42a186bf01be054c05580a9000a22341f483df07d616ec317813f00b6233404d8847029202fc038c8150a61019e002802d01be09fc633888d0a56019c1f5809100fe2334191807081231b745218c6918ce1b540a98093020a291c1c48067148a09b401683eb07d214ac3f280ab0152219c089800504fe1b7c2d2888d029602242dd862f0122037c24d82c8812301c417a809101be2332048c09b05e2024452085b102a22914433897709fa18544d0843113d609ba038c0f104ed019e06f8093148e0e24295802d0fca054c5218113000a09fc36e8c6918ce1b5444680670a5600b43f28113000a2234038852b0606257451f840b08be0dac18a82dd14820bd41778a4504b61174475841a80e313f4091808f00e2026a091c52b005a1f9408980df000a09fc44684fd119a01c416440678296022420983bb014a019c04d832302a213f44338a4504da0d2417a82f105662902038c13d064601c2089c00504fe223a049c00504fe223c52281051316291c49d8367148228fc0498112805b00b452240f183260664248402d800a037c13f802d01e2290451f830f157213ec46680d681e3291c0788861148503c6016852b020a001406f827f0dba31a463386d5111a223c46684b9013603541918a3f081610f409e813b18ce00b406f800504fe223c52388cd01aa14ac51f81cd18d2071c25c813d0876223419186dd0daa06640cb85dd148602241dd8233024609a408d8a3b102a03c43d1883b084e294409c80f88247037c0918105000a09fc016888f119a14ac1b38a3f013636ec6aa80d910b60d0407d8d6909be315464781df0c82051c002827f1316223c1b341479c5219d46f38ccb0faa)))) (q (q (ReplayFast.packedGroup 6 0x17ec522817701aa014c13682550e662354096808300ee076a02dc5690a621134223862480a7290418785890ada28ec09f842500b6038407782a4808f011c0f180011482001400f826104fe01a2023c0050fca1f8c06a88dd0636007c0008a410a2e1e142fd852b0c9e01ac4594027804e058435a81d51316150c3f188dd0e52067a00fc1e30002290402988d3000a14ac00f80210036290451f830f08160b8c1b885ad034e02cc294841d08461e2422384d7089200fc37888d7008d014e0008a41026228f2013c0050d4e28f200bca3b17a216543f3400383a207ac0344001948a1f6c0028a3f0006051c0b480cb0d6a014c00b8001062a0b7406a8a43107e009c054803f0f5e17340b680b102ca01ac0a7402780a601ba00bca3d00060a843ed8005147e032c18386b5023a246c01380170346290a00bc01700d60012013ca3b00ea290c09e825d03b21eac05287a102ca0ff401380d480a71f6c0028a3f03c6014c35a80cb00060a846518065188238a46478d5501b2007c171867506460fe404980a10fb6014c0028a3f0d6a0b8c065801f06460fe40498a3d1486130c00b40a197a203342f8805197a205e42a080051476165405a82e1148636ec2618da5106a2eec2418731089e15541088055047237143e1857300a235a2049c43b05de0d2405f855b12ed01be51d81e300060a843ed8005147e032c18386b502d2047448d8a4304ba0294050814f02ca206c19f85170a3a207c1fe81b5004f20fc1364017800a28fc065832300060a8409e8169004e246c08e80930fb6246c08e88e3000a000c09e8169028e13041c4806f019e00fc08e891b0d6a02a405587a102ee141c00b887d1485024e0a783071036049c20385170126022413f82c8812701e421e841701e20bd40ec40798296054c0da884080df28fc048814b0b9a054c0da4065804e1f6c48d811d11c61304002876b1486130c51f80cb005600f426d8515147a04640aa810480a700140e386a71479000e001811d00ca1e140b08053147d019635a81e500061f6c002827f123604744718a430efa28fc065806501ce12e40718387046207e2032ca4301b6000c002827f09861df4049843909960a741b487db000a290c261827f1236047447184c1003e01e4084806f147a04f4069851d00c9024e08e80c10fb6246c47188ed11ca130c06d80930d6a000c260800511e203ac4d0817105da25dc069849b017d03ae09586b504fe1c34529873d022a1d7c0358113147a06343658a3b029e0e7c0648531017d03060ba817b0799024e0f28003000a09fc0498129038e290c2618a3f019600f426d80c10126071c51f800300a503062fa80c1029d039e2fa814f060e0e1c0fc4003823a000c07383cc8007145c00140e7845e28f40c44003800a000c13f870880a71f6c08e800501b62a143c2852b00a6038e35a8323029e199405f84cb12ee156c51e813d0859036e00280ca81a7001413f81eb03ca01a4065c261147a290c002803901a6290420584c30096032604480c8809700e401280cb062a012c29440d384fe0012068c3b51489033e0918a38818b036c00240c181a228e205fc98b02a102c60a18a4481531dbc05f409d81ba0e0a047c0a91471022e06e81e080f301e451c40878eb6291a040c27f01a501f629380f880eb2114523406b83ca2332029c1e50c69009e001800480270794647818b03be218c6294007802601d40038a411486291400088c900fa310403f401383ce01d40168ccb004e001c5208a45119201ac71b8a4301ba1a0c02982bb1c52323c1f58de7076a36946dd80010abe1f54009808507e2018c0408bbb00fa310402c8bd118aa2012040c075147a3154419407f82f211ac5e88bbb00b305f402c407d947a0eba03aca43148a009c0298c8f01ba23243418005005631040c7818b147e355406c86a9000e2904035809d036635a471483eb1bce0f541da8da51b7601f40458001005a09fc134807501ba1a0c52282a103d6213c35a84450cfe00143c38185037a1d1c0a68327107e075c2b880e300b61efc0874075977601e4235872b0abe137c02e873500da3154455406d991e03d2035c52f004d001e0038a3c80b306942864007813a01640138a4301ba23243418005148a014c1ee807d00fe021c045827f0a5a149c27d836f147e02cc03a814506e609043db80070ac60712013c0050b76022c0138087147a039c002827f013a109406e8a43148a01f403f82a103d6213c370806b028a28fa035ca3f04c61d34261811a804f001442a8a3d0e4628fc045806d0d6a03740738a45054207ac46480f314820014521807d00022bb44ae884f004e1e1c0cd818500ae20fc2b882bf01c5009e073807d01be037452282a103d6022c520806d109e0aec71b8c55119203cc4ae86a9022e267c002840b0d6a02742ca8e29148636940008bbb0152009c06f8c8f1882063c0c58bbb08d6157c520806d01ce315445582bb1c6e2bb406e82a1022e267c52280b1000a102c12f8a43119211140ba8173013a165471483b51b4a36ec04382950e821b641d3810301fe23d45e882570fce00541f8806b1bce039417e4027804e04ac36d8324804f03cc0e58bd1191e31040c7818b08d6157c4558a41148a02c412f844502ea05cc0d983b501ba36ec07b86c50d96038c0d680810da2009c2b7866f002a) (ReplayFast.packedGroup 6 0x1a401a80390d861752004c09d000e290427d88ad000a0c3c4594007813a001c19181c7001214ac015803f0a0200ca004c09d00120d04521867b01be0014117881b0a2e2102004c009000a001c0e380df007e014421d800b013a0c8c0028d5501b2071c35a840b063200c42e3801b000a003c0068a430cf6037c010822f04fe206c001851702d201e200dc341029e094c04c8d690972137c01e400b8a62022413f82c8801300146aa80d909be037c64781c7003e31040c7818b148619ec079864105c235546dd8e29076a00046f3803700cd001e6dd8005038e007c6208a430cf60ed4000840b003600e40058023000a116c6dd81c7003e31040c780df191e062c12f8e2914860ed40008de70a5605dc003800900762f4402080cd1ad200546aa873500ba3692011c5cd01e6008c00480290876051c19e8785004a01f40c4808901022244086402388b600146aa80d904c235a426f8e2901be379c5e880cd0e6a01746d240098012249c06f8c8f000a071c00f8c41031e062c0038641194604f4170800b08b636ec521867b076a1ad4014815f028e0d9c2e6802301820cf43c289851aaa098428e80d91ad2137c01786bd0312087c03e875f014a0e9c529843502ce0bd437884f902fd00be000800504c235a46aa845b038e38a46f38bbb017a08140334029827a0014521867b0d6a102c01481770fb21e842e689730326156c0174029948619ec01487a50b96179c0e1402981be323c00281c7003e31040c7818b0c82328c09e82e10032006c0e4803908b6097c714800108160aec71b8de7177616ac04780bd005201145e782050352082c27d80471ad200546aa8048800f001401c8a430cf61ad420580f3000e290c33d80f302be05dc002815d01120c9c41183c3039603b402680a30329001e00381af03960a54025400781ba010c17a8389004a170416e80070851014600286b51ad200fc18784b9034d00de651818f191e08142a0802d18aa2282019c0051aaa28fc06c8a430cf60274015803700662f440e787a910ca029439584df007a0a42019c13d005636ec24980051aaa28fc06c8a43076a007c62080df1c5200046f3817900660a84066851b0a3217c439a803d024e0074217850f1b4a0d4402e403381be323c00f8c41031e062c2af802b006e00146aa8a3f01b2290c33d81eb006610bc2f8803c808728ec076804d03a500fe04e8323005600dc521867b0d6a00146b48043029e04cc24880b705ea0d5c51f840b085e14a428b81eb027200fc22281690e7605dc028809d029e04cc00080050e961aa41938181105e0762028c147064e1f1a021c1311ad100f606f8c8f003e310404e86b5029e05240bb803b1b7602741a08a430cf60ed4015801f1882063c06f8e290002379c6d2805d0e6a00b409e849105ea00cc62a88a08077290c33d818f0316190403f855e806700b4647806d0066073c5e8806e8067328c17087748057037c647801f1882063c0c58e290002379c04e800509f635a451f8d5501b200ac5dd846b0abe00ec52280dd14860a8419e815f0056001435a8a3f1aaa036427d8d69003e3104714809d076a19ec0f58445085e0d040a784df017e13f419385e9006500ee65182e10a8208142f887350076000454484f91c520aec71b8de7024e10bc00e85090a1e0d446d2871900a500ee1a0814f026e3692019c0df191e063c0c58bbb08d6157c0008de7148600146dd866f110e070c6d280c700ba095c39a402b800a1ad451f840b151213e4521874700560c0c55284d70b9a06fc25e84fd02be06143ef83270322035405d80a50066145c23a812b11960d340f98787148900ce085809f079900ae35a8a3f151213e4274809d148619940a78165024e1c5c00e85170a12143c3db802b035e18140e8833f148a02c404381eb0b1a05a40eb402b89f213a404e8005147617dc20f859f0f25007e00f809d00560c8c2958155029e00cc51f40378a3a04f4249402b8252001414780370056001401b801b0032007c147809d147e136c205805102ba02242a981cd147500ae51f802b09b6102c01d80c902b5007e0948005051e007c51f86b506ce0c0c0ac803a803f001404e8a3f007a04a41918043000a28fc20586b506ce0c0c04e8a430646053c2fa82e30a2e1f4400f855b010e04f40464051947e00f40158129051e056c09286450646053c332843d0121000600280510002184439d8097011228f40aa8157147e170404d4053948629146dd83b5010901466aa8005147e036462081e301420004072808317a203342f88ca31476014c39d8a4302c61e1430880a7191e1ad4714809d0816237c04789750f12053c14e80d101f610ec52080511489029e0f180051486000402981630e761e1440d40a19486000439d877c813b01ac00240979486014c0b1869b1486001402981630f0a1832024c80f0091022e1da87fa8107186c0004077871216a2024c573009101d62ee811080df310444b4065994618ea02dc7e300b6022a029c17702be014a02dc0ad014e0272029c62f0001011e398802d0779009e3bb82f10691007e4bb847f05da1f82000c00504fe007c00280011482078c1308069150a00045208005147e078c00f8261060e290c18783bb040602240a7832302ca04d402d8097004e1424287851702c6001451f86b5008e000428e851b0d1a)) (q (ReplayFast.packedGroup 5 0x2240fd40019bce00140008003147a115c0b7816b001e001400080030b760fac1f683d908ba2912007ca45123e0f8a006c00f0009000e0068002801f01c422b400d804a008c0138106800700140008ccb03ca323c009802d18aa28f443188a10abe1f5412584570b760fb41f583d90bc231040018e29004a36945218d550be229146dd83b5106a00740af81770fea05045dd8853002e0184006800e803b001451f816b02de01ac0118597060600745218a45076a36ec6aa8e29004a058c6d2800103ca323c0168ccb0c0e18645dd88ab00c60034108801f047237142ba8061009e0eca00eca3b0ffe14c40a582dd08e6127416a400f9b8a084411c801e8007001400080250046290c51f802702c6238c47784c100d6079413f8003004e008451e40038052215443d83eb07da0c8c3ff8a3d073e0074298809305ba10a4522830705ea000c06b800e805300145e78a4302c6008c47188ef1776355451f800100d638a400980251b4a0794647802d199629046b48a3d0bc231040bc855f01d229146dd87d5076a20d462a880500c615cc0068211003e08e46e280af0f8606cc3954027800a09fc4474021800a000422b85bb07d628fc187826100d6008c27d845f064617740448021004e069a012c0050d4e28f2011c023023a2912011c7db1482008c27d8a3c80471f6c51f80050fca008c0da8a450fc6015c520831b03ca09fc015802508160012012c025005202240d388ad088e11240fd4029800a079413f8529004a00e40394023800a102c011805b148200a4015c00506e20ddc0f2827f00d601a4129851707a2147419f402980460c6c0ae8a41004b001413f81e500d6171c2948531007222b403480950a2e1a32011c005148214ac011840b000a01ac52088ad063609fc0f28529007201a408980950a2e2a2c2b580fd11b2047a011c00500d622b40f2827f06ee0dd41b9825300d2044c0628095024e143c3c982f506a60d5428e851b05a601ec25180e0804300140f2827f059200e41bb840b0a51007e7148054803b01d4002401b85e610ec078401981720162007c25d014a06da000c00501860002004c00902d206d40a982a109f614ac4568161148a001c09e8001061e0014205809d001e0064093849d003a08bc327842f0f260d2428c851b0a1e070417987b70b66107415283f7032e0484124825c801f027427d852b115a0c3c00288b2801b290c6d2844f01162912005c101148900265218a450cf6142c09e84fb013a002c29588ad001a0064004400b948604f427d833d0a3a0b3c1788a43148a19ec3c2800709f6002a006c323029e049c216400b800a09fc09e80df0816) (q (ReplayFast.packedGroup 3 0x146d28a430026096413f8ccb148a36ec1da8e37147a17843ab8c41111e0024001800f00021d5c4318013005a332c5768c55001a228471480e90abe0aec3ea83f1010900266aa80111c52002c3ea80150011002e0078003148a19042af803b01ba05e40058bd0802305844c5897a801f07946474003948228f400286a7000628fa004c00114860ed402f8da48007001427d830f01be09fc0088003000a003c13f8a45148619ec06f8261001201a40e88138801f001413f813d01be09d40078005002209fc27d830f01be000a007c06b04c20c8c0a782c9060e049c0448407003601da001c005034e22b422385310892) (ReplayFast.packedGroup 1 0x291451f8a3d0002000c00286a7000d000600780031486291433d8001005a332c51e8c550bc2218c4508c4100c6019440288ab17a200645dd4001801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000010000000600000000000000400a00850000048a4000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000010000000600000000000000400a00850000048a4000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000010000000600000000000000400a00850000048a4000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 50, 53, 55, 59, 62, 84, 86, 91, 101, 103, 114, 173, 174, 204, 230, 235, 250] 0x4000840000010000000600000000000000400a00850000048a4000004000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j14.mp hpred)
