import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1b43584b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f478881)) (.fork (leaf 0x1de2bc5382f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbbd702de)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e638c69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd9dac248)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xcad8e240)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x18622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de39c678c7)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1288a0)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x73066)) (.fork (leaf 0x1e22c457891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc357f2fc)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43b875) (leaf 0x11161b434))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb824c)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b23544c859)) (.fork (leaf 0xe618c29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd259d338)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19626c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xeb5cf252)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c698c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbfd782ee)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f821) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdcdb224a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b899)) (.fork (leaf 0xea1cc31833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22644a889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xced96242)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63cc6d8d3)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe7dc8250)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc758723e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe37a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63dc79873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd5da4346)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c71867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12b826)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac2582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbdd742e6)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdbdb024a)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec59893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x121892)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239471865)) (.fork (leaf 0x13224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe6dc6250)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee35c69897)) (.fork (leaf 0xda1ac2682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2ec5583b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12781e)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd45a1246)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xed5d3254)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13625c49883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c629c51883) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12689c)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc31833) (leaf 0x105603262))) (.fork (.fork (leaf 0x107145) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2d452895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140850))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xd0d9a244)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239462865)) (.fork (leaf 0x15623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xe95cb252)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1de1bc35867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x120810)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xe3dc037e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd7da8248)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de39c718a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf15db256)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3184b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e478881)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbcd722e2)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12589a)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xcbd9031e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3a4728e3)) (.fork (leaf 0x18624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1a233c668cb)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5250)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1da1b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x79072)) (.fork (leaf 0x1e22c457831) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc4581300)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5589b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63746d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0x132834))) (.fork (.fork (leaf 0x101147) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11a804)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12a8a4)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5602c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13625449883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc0d7a2f2)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xdd5b324a)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439853) (leaf 0x131832))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722d452895) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x122814)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3a472865)) (.fork (leaf 0x11e23445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x129822)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc7d8830e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3783f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x107151) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf37c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x124818)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf05d9256)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a228448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11d88a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b124a)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2cc52895) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcdd94242)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da39471865)) (.fork (leaf 0x19224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1be36c6b8d3)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe75c7250)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc658523e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43a85d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e1a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e29c4b837) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2844f81f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd55a3246)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c718c7)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xee5d53a8)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x6a054)) (.fork (leaf 0x1822c457891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc2d7e23c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1dc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b724c)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235464859)) (.fork (leaf 0x1e61dc39853) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce12423843) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd1d9c244)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea39462865)) (.fork (leaf 0x15623c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xea5cd252)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc9d8c240)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c718c3)) (.fork (leaf 0x12622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f62ec598ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe45c1380)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd8daa248)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc70881)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf25dd256)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3184b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023f460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbc5712e0)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12581a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xcb58f240)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x10d1e3)) (.fork (leaf 0x14624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xe5dc4250)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c69897)) (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7506a)) (.fork (leaf 0x1622bc48831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc3d802fe)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e43b869) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe05b924c)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x107607262))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xd2d9e33a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb355f2bc)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc5588f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12a824)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c69897)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4f01e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x12e25449883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a839) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f821) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdcdb2362)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646b859)) (.fork (leaf 0xea1cc29833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1722844c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xcf597242)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1922a444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc838e)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc35867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc758730c)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3785f) (leaf 0x114621440))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689510))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf24e)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20230440841)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd65a5348)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11b806)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15e2ac4782f) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12b8a6)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd618c2582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11d80a)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x108175) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdbdb035e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722d459895) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xcd593242)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da394718a5)) (.fork (leaf 0x15224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x108153) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe6dc638a)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d459893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11f88e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x202384688a1)) (.fork (leaf 0x102a03) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12789e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4d897) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd4da2246)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e2444788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xeddd4254)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c63897)) (.fork (leaf 0xe21b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5d03a)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11e88c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d44c839) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdedb624c)) (leaf 0x1de33c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c4778d1)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10915f) (leaf 0xd159b244)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239452865)) (.fork (leaf 0x13623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb155b2b4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe9dcc252)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12222408809)) (.fork (leaf 0x1e62d459893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x120890)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e639471863)) (.fork (leaf 0x20220430841) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da394668c5)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe45c124e)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd85a9248)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c71867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb956b236)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc78881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3182b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c53867)) (.fork (leaf 0x16224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbd5732e4)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdb5af24a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x10a16f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121812)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d2394718a5)) (.fork (leaf 0x18628c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1b235c6a8d3)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622a453889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe65c5388)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc4d82302)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e434859) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac1682b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x123896)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2c45788f) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xecdd2254)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x5a034)) (.fork (leaf 0x1822c4578a9) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16625449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc157b2f4)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d454839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629c51883) (leaf 0x143856))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdd5b3364)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439833) (leaf 0x1318b2))) (.fork (.fork (leaf 0x102145) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x122894)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d2394628a5)) (.fork (leaf 0x13623445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1ee3cc738e3)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1298a2)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459833) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc8589310)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe3dc024e)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe619431843) (leaf 0x124898)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c718c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8569236)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf0dda256)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x87)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbf57723a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c48821) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c64859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xce595242)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea394718c5)) (.fork (leaf 0x15226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c738c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459833) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc6d8623e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2a4538a3) (leaf 0x147e88288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f636c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15e2ac5382f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xeedd63aa)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1b435865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x72064)) (.fork (leaf 0x1822c457831) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a626c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc357f23c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xdf5b736c)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10c15f) (leaf 0xd1d9c336)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15626c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc5582b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xeadce252)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xca58d240)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x14622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be35c678c7)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x128820)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd95ab248)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e29c4782f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x102169) (leaf 0x12c828)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29d417a43959c6e0f8471c43919cfa121c73f438f8f5a2a643d5438d8e7e20c21c5ce8d046a3a3a1c1c6490c8e082a1b1c9c306c316fc337435d8fca0d721afc11904150d763f1820a86b71ecc3da8a30864b0c9450c4359936a26f451843578e6e1e8a1a8c3af14ea0ec21a6c839159e20ca0e0c1c1042d0d2664881d919250d0e0928437030d0cd63d28ac50f4507be0f78a1a837706ec50e433194420bb412c41eb83d6286a196ca190c82270c337432b8fd2082a194c235095101de03b854314310c96320831c83eb07d450d4323842e0b9c39887aa80db01b42958a1c8093287c1d583b300920f741084321886e10e430441b7906206dc41b431d943227143374317824a0f32189c99d130d0c4641c8ac3106d0c364e087cb10610c263848691060f1a3c17343058f4e2b043d542f9931a2b444c442ed917a22fc10542e78f6e1ec410b42df90820b7a170c87d10ee28c2161c2c3058a08220ddc1bb10120b7e422821685bb01d40e442bf8b7622fc2cf42b78c262aa430642b181ca039c10842af8f921f3410542ab86aa210441d41bb943a20140dd8808854f0aec15b8208854b01a405942a385820afc10442a19d5a3af211fc23f19e90a7e11f8cf2853b08fc678429b847e33ba14cc23f19d903360668c0a852f03346044295819a301a146c0cd18090a1e0668c02847308e45fe428584722fea141c23917f109fe11c8bf684fb08e45fa423b84762f8213dc23b17bd09e611d8bdc84ef08ec5ed427584762f62139c25d16fd09c612e8b7c84df09745bd426d84ba2de2135c24516b9093e1278b4c84d3093c5a5425384a62cfa12fc25316790906597825f04822c82133c25f1639098e50585aa84c3283413142599442270439f890a8497184c54c8610848f087429387d50a41090e06d8a12847f33a40008cea8043284c06b802101b908f6034806484772f541148bd684732fc45f981278b82170c50c8127144103365ff822d1801002e0058bbb1755002e13080cd04ba2e0412d8b7304b22d8c1278b53047a08ec11f8243048e08e40058ebb1d722b8a005c00b15e108e611c8afe848f091c584424384862c5a11fc23f164d08ee11d8b36847b092c5a240cd84ba096c122824f04a62e545cb8b83170a2dfc5b78b7116ca2d7c5a68b3f019a090411e8b1f16422c6c58780cb161903365978b29019a284a130cb99174d097e12f8b0b04322c3212fc23d161d09765ba822b16ed096e122825916c1091612d825d048a090411e8b3116662cac58f8b2116362c3c0628b0c84bb094c5a0425b849e2d3a12cc25904a6092c5a14259849e2d42129cb3900062cea127cb47043a2d22125c23b048a2cd211dc23f04762c9211fc243047e2c52121c24704862c1a123c24704963ae475b8ae08497002c577424784722bf2122c23b04822c8a11dc23f04762c4a11fc243047e2c12121c243048a3adc75a8ade848b002c576424384722bea120c23b047a2c4211dc23f04762c0a11fc23f04823ad47598adc8483002c575423f84722be211ec23b160208f411f8eb11d5e2b6211fc00b15cd08f611c8af4847708ec11e8eb31d622b6a11ec00b15d108ee57b8239941a2bca005ca0915c900260048a95001508de0048a93001508d60048a91001508ce0048a8f001508be0048a850015001e0048a73001500160028a41000d08b60028a3f000d08ae0028a3d000d000e0028a3b000d00060008a39000508a60008a37000508760008a35000508660008a330005085e5078a0b145908465068a091455082e5058a0f145108265048a0d144d080600589ff001107ee4fa800a83d327cc00541e393b2002a0eac9d70015073e4ad800a838f256400541c5914e002a0e0c753000d06fe3a7800683771d2c00341b98e8e001a0dbc745000d06ce3a1800683631c4400141af8e02002a0cdc5d7000d065e2ea80068327174c00341818ba2001a0bfc5cf000d05de2e6800682eb172c00341558b92001a0a9c5c7000d05462e28006828b167400141358aa2001a097c54f000d04b62a580068257152400341298a8a001a08cc51f0005043e28e80028213146c00141078a32000a082c5150005040e28780068203142c00340ff8a12001a07ec507000d03ee281800681eb140400340ef89fe001a071c4fd000d0366270800281ab137c00140d389ba000a067c4db0005032e26b8002818b135400140c1800e134c00240bf800e134400240a9800e133c00240a3800e133400240a1800e132c002409f800e132400240978006131c00040878006131400040858006130c0004083800613040004081800612fc000407f800612f4000407d801212ec005407b896e002203cc4a50011018e251800880c31124004405f84ee001202ec2750009016e139800480af09b4002405584d60012029c269000901461338004809f08cc000404d825e0012025c12d000901260958004808f04a40024045820a0002021c103000101060808000807f0214002403b8102001201cc063000100de02e8000805f016c000402d80ae0012014c0550009009e0298004804b01440024023809e0012010c04d0009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x112650f83df0891158e4e08a21138a271c18b8a18835b06840d64561933622dc4c342bf84520afa138c2711445091e2b28633048d157e50b86671536199206dc0db01bd0d461a88a1e879b0f34510455d8cee28622adc673143115663318a168aaf198450b45558cce285a2a9c675143115463388a188a9f001c38442ef85de28722a6c0010e2508ce11989648a97238c50f4549921a28822a3c915144115164878a20846b08d44ed4543800a1d522a0c90b144114fe4898a20895f08dc25740b7816e284229dc6d3143514e63678a1a8a6b202c50e4533900e2872297c809143908be11788ac87570eac50f452d8452042a178c2f114390bde17b8a1c86cb08bc1b242f585ea2872295c21d00c902ee05d8a10816702cc50840b5816a284205cc0b914210ece1d98a1e87530ea450f43af875e287a1d6c3ad143d0ec61d88a1e879f0f3c51043d787ae28821eac3d514410f4e1e98a20889f08cc227417382e628520b6c16d14290166001805882d305a450a416f82de28520b8c1711429105620a8a228a4b08a42cf41cd839a28620e5c1cb143108c6003823083a3074450c452191ca287a28fc8e7143d14764748a1e8a3708dc4f84009801227da28cc6d51435145e32f8a168a13237c50f40d781ae284a0f8c1f1143507ce0f98a1a8973087429043e98dae286a1f1c6d1143509e63668a1a84df002425c425387c60fa45174035806a2852048c27901222f245e58bc1177e2e6450880ed17522ebc5ce8253170602745c2409184de2ea42848a1117322e741298b8301222e1228ac21503ed144e6d584211b59144650d86cf155a1b4a0b5c16b14291226144828f04110d0e4e1864109110c3639f830c805b0dcc1044023805a008c1a140dd81ba284a271c2190eb613dc271450f9422023c07580b48a1b105451144d389a62cb2137c26f17650e461c88e828a170e44740450984de2ed2262c4c516b112fe25f8b688a0f287439288871009141650b85290a07285c34086628a03287419f84ff8e4a2032156cd59055a356a27ecc910d0a324a27cca23084610e41b3841489eb36ac4238dac89e71e4c50a8035142113be3118199042e13b6002821089d3333c1108ccc89cf327c6508c91192632145388c7c89c335643dc8d5a89bf19bc50c40b1942202cc52780b08873254421c8a2089bb04941ea44db858611d226cc7ab060a1d041e944d785ce12dc10b44d5814a07da1e8c997132a28c2138c41514f109ae421883f146108863798a1b0442284a12eca1b03fa07b212dc1ab03520822122c5bf0c1108ee17f8847143908e61e88a20819b086427140bd942e199c5528662814f28642db867f0ce5002e26a84d7019a08e41278bef047609c4135800b048a096c12e8bd117a62e6405e8b83177e2d540538a10817b2d745b884d917062efc5b280bd142513665bf8b6d16fa2e4c5d18bab176d09ae1358b8d17322e82138cb9904e22e8c5dc800b17a5135e0a18c1889ab3074615427b8286305a127c27b09aa09bc5dc824f04e22e9226acbcf04de2ecc5d5426f849e2e645d0425384822e22127c24104d62e3a120c26f09aa135c127825309a6090226bc4c516b5135625f8b6a89a72ca427d8b2a89a3336c0038cdc899f34540028d16899b1d7469244cb942637941aa8de68993132450f8e551286394a264ce53084a39521c8c3911cfe120473e4391943e0e42263ce9d046e3a7a139cea500123a9a138c26b172609cc25f825b16dd09ae13884c7098a09aa263c4bf16d913165aa8a1716ae01b45084143981a285460781431445130e68387411a1107260e48a18898328642df86e90ced12fe5b2807716cd12f66a98d671ad235646ad8d4d14fe351225dca190b7e1ba419644b78e3e1e5225ac885110628c2259c6810cfe0b9a258c665142d12b609380770cda0722254ca17133a1982253ce3707ce38e20bbca1702aa05443304103942e040c10b81770326198224ac60d092a040c10b44a5943e239455e88e68947122c348835a8943200c50e44998cba285a24ac60902a61832245c6950d320b9a244c98515962632240c9af142d11ce39f883a88e3048c0e4446f811e284a236c3dd07be0842235c389070e0822234c41d084e28ba230c8051439116623f836f08e9114e4708a1e838320ec0e0883088a338dc4908e38889b21744308216889718745184425884a288a224c11506a1111e50f83df022a0eba221ca23082a29f2220c3d714be0f4221dc217000a0ac20efcc9103be324a195c7eb065510be3af820a8853249451843919cfa39fc1c8899f1439108642a884f042d10663468a30882f248c4938a3088270d744c24411988a316a06fc0df1425103e4068a1c881b1cfc4a78334880f20ec54f883887ff16e433741ed83da286a1fec90f1582244a1f9ce67046639a21e5ca6d03d9070609681c0878f1cec48543c59c6e38e4495892d042d0386509822301c10f0e0708a128783085c38f880c81b7284c52580da8773262455b898e80ef01dc50943b79afa364a1dacdf3045e37d21d2ce8907490e9e33c8a1887170e2c74943a587163a42179c2f314390e8e48d891914610e864888a20835b28640d683a3142d094612883a0874719fc33c43a18e52287a1cfca21121a2b5c488438d93820e321b1c36314310e66318859e86c3273c1b042f385e6)) (q (ReplayFast.packedGroup 6 0xce419346ef88a6060428e41f1943607ac53281f0819b139406646eb943216cc33f855c8dcf066c0ba855c81ff1e3407f8794878328740dd82df0a520f02372c2df042e1c7c29a46d9944604fc36bca230846110a0dbca19036e154c33f8216835b06840d68a188dab287439289ad08c11b4e2938556835b16cc0d644819362120450e412f8a2e04bc2584677943e19a433b46d1943a26b42834099812a026410446cf887210fc3d146cd84161abc06646c1834e069432746bf8b4e24f4284468b8b6e15721b8c47f06e105b650a816d14ba05ca325c2e70d16192a35ec5df027e09e2358c94f04891abe2ee85db04151a7609d82088d331c5c395854c87fb0ff451046958f461e9c0d9849486d70db41b582088d230484296468d943a149c4d68687943a1c943144679842e0b9c39987ac8cef287c28e851f0e4219d62d382168ce7169c2ab4671916222cc105466f8e361532336c48108fe262a335c09b090d19a648e891f042d199e1ba836706f6287c4cd89868ccb1c6c2ba43718902261a016c3710059198e08a81708cc3069c0d282088cbf07f4103853a823f047c296416982d2298c0b5465d83120634108465b86f2195623f8474890f084c0fe813303ed11062208a20890312042438a1e868f0d1c4438a1c8c9f0a4414982088c9b22dc45c820a8c970d6c34382e68c8722dc31cc7370a9918a650e887b08c1185650d85dd0ace09e22d6ca110176292405a459382460f322c8c06b016d163e70a8e2c8b1b3854714429d9c0e376c14e458b9b6237122c4cd871b41161e6c38d9a8b0b357c6ba426d84da35222c1cd351a91134669a8d4e899b13442664581992e32b22bfcc97196515f66358c808af731ac643427d84fa316a049c093186d13be6108c3689d3024c61844cf984230c2265c4cb099e164c70444cb8996385a267c4c9053a16446ee44c9898e163c6e344c7898616346d944c38986162c6ce44c3898616246c444c38532161c6bb4299850613a46b0428384da133c6a5426d898609b4141829919fd130e2618d3684db131c13685851989131e2558583195d12ae222858119311116143857f19050a1e143857d18d90a1e13e857b18b909f611e8287188d08f6049827d1865050e10e8011054608f2049c2750286308a032c21d012601a40cf806487e7186c0ca84ee8733176c45982290b7616941cc42b593d616b2133c4450569095e2558256848309045d7826709922f1a13ac24104ea131c5d8439187e60e422cbc5970721166e1f9859a8c1b165c2cd45fd9c6a39122f8ce331c89179e71a8e428bcb38cc72145e19c1e388a2ecce0f1c41175e6e884be8bab36a46df45d39b4e36fa2e8cda91b79173e6d38dbc8b9b35f46ca45cb9aaa35aa2e4cd571ad5171e6ab8d6c8b8b0a6c6a0423f997208fa2e1ccbb047d17066478ca28b63323465145ab991e32922d4cc6318ed002e0058c528b3f002c62842418b3e09045c5459f970e2e7a139ce9704e50a5e74a8272850b3a5c74d427b9d2a3a6a048c091187509a60488c38801702440058c3c849f09a461240918b3e09ec14b82850122093c5f6459f84d230a22cec269184d09ce74c827287173a2c1c543919cf60e422cdce790721142e73b850a8b3339d428543f39ca20fca2cbce4f07e5134e72684d28b2b392c26944c59c921312265c5931c0912fe6f184be853f378414f43b59bbe0ed42658dec876b0ed46fd45938b22164c6ec84cb1bd1164e1da8df68b23370c2c7cdaf0b1b36642c5cd850b1335cc2c3cd5d09d3351c267c4c31a650a6e682829a852b340c14a428d9a020a32266ccfd0505130e14c84cd099e33ec2618d0a899f133c68c44cd899a349a11fcccb047d09fe664827e84ef331c13b44d1998609b214cc5850532134466084e919a113462688cde8b0b32ac2c1cc950b0331fc2bfcc690afb31642bdcc43050f30bc13ec143183d09d65e28266828713240a1828704fa2f9c5e182748287050c60844c9975a131e5c38b9a84bf2c6c12f42a19632097a139c2a104e6131c751427384e63aaa150c2a10992131c75044c984e63aa21f9c3f31cca132472d43f387e639ba269c4d31cc6132472c44d387e639b2262c4c51cc2132472b44c587e639aa25fc4bf099637c225fc3b51bfd0a7e14f84cb1bdd0a7e1da8dfc853b0a742658dea853b0ed46fc429b85360a742618d12853b133c690429b899a34ba14ac2950536130c688429b899e347a14ac4cd1a590a3614682950986343a14ac4cf1a390a362668d2a85070a0c14684c31a190a362678d1a85071334694423f847e0a0c2748cd885071344673427f853e09fc2748cd684ff13446724277853a09dc2748cd484ef1344671426d853609b42748cd284db1344670426984d20a540488beb050509a60a18c1484cf099c146827f04ee2fa2133c1431825097e13684bf098a09a412f826709a515e62d48a16870300d45084375870228841ba88b5143d15de72e84391cbd12de45c85a50c72149224dc67d0d021a0c33f8217096a12da225c843107e112c16f4309800e1b6c1844473892e126c2398a20821708a40a3811f021515d600087630e721c4a2b9ca1b027e0972280c3390a0115c619c8a1d133214021aac57106aa284a2b8c863064d15be114836d0222042a2b6c21d011201d4032456b814a067410a814d03ed) (q (ReplayFast.packedGroup 6 0x2d2430c5171336287a1afc11b027614b208bc1170af2287a0d8c0d903620d7a42ec4e11ac5201e19c82bd0e051d463ca80ff037e085a1f8c7510fba262a0d1c3f1034628620ccca1b01361e820cacc3f188206540cc82108fdf03a40758a2e8f13017c1084275848209d43e28ba88e1309442cf854c8aef25243da874884fb09f42bb878884fb287c2bb8e310bfa201c384425f8fda30b4508825f1732307413e47558aee1d523a7c5770e11165e2bb85968baf1d3c2eb429d8fde1d3c14e44c58aee1312265c7ed0fde1d3c3a9874d099638b21dac74f076916763f6859c899b1d34266428d8e9a0a3214ac74d052917163a685c4849f1fb412740938ea61fb404940918fda0242141c7ed0e9a1d4c141426d8ea61fb43a6826c888b1fb43a9844489871d4c3a687ed09850a663a987ed0e9a0a646ba44e98ea61fb427444ab8ea61fb42558cac90ab1fb43a9827c847b1fb43a9823c84eb1fb43a9827484831fb43a98240850f1fb43a98287190d16a600585a88c1b15dc30643918aee0e422cdc5770b35134e2bb84d28b2b15dc2ca45e18fde17822ecc7ef0bb10a7e3a7829e897f1d3c6e984be909f1fbc70547278fde383224eca11011e0ccc05b42518e4e094450e4225893a10cc1a9822504dd053e091852c829b05340a78208905b139c6328c6e90531a6c34b8216904b28540fe813f02d502e605c8a43016d208639c807a8a5f14cc55c852e8f3726643cd481f9426023c06e406d80da285a409c641138a2612406c5371069202e50c89c30b7e15721fec669115e0ff2404c8af0cd2147a403ce3f1c8211447138e2a900b38dc3ec8e3890071d943ffc89110e907d631686351432068c10981f48fd70ab46a68d311a7118be2a88aaf09bd02561aa80950c9d167e3ab875b04150fc63178a1684d324841f88a2080171fb42cf8269185a1fc43f5800a84d309a400547f18322306a3f7ca231c020dd470147ed97c61fb45f18be5022e28523f6ca1f0af22f922bbc57714451d4e12f8a108e9b1d343a98a1c8e9f1d3c50847eb849e0242372c6e514390f6e50d808d04360f6a3f0c98112ea1502168c2db05a202ca3ecc93d1276085a3e8ca1714321a0428181290aa5198e0c486628d7f1afc50f47c5978203b45df41b9837214fa37bc6f7143106ce0df81b3107519ce50b867f0ce51f0e50b867f0b4e12c23dfc73f122d10964a18425143d05fe28b817f0ab11ef602f8303042106e60dc85408f4b11dc23a47a1943607f409f81ee8e1f0b9c38782168f331e6450c479b915e26223ccc9c30d15011650d809b144601142b98a148f2f125c23a406580ea0192038c0710e411e2e20d8a2e8e2b20c438a883b025a085a3c4ce310bfa1c243c3ce3f1c820e547128e2a890b38ac71d42a1890a12ba120cb990481097e150803504bd1e1669c8d4c8f0738dc49e8e38832330fc0c88c408f03267450b477f9c3238aa12aca1d0e4e282412a477d84f60a5a07ac2450b7e03d23bdcc3f0c4631023b7cc6718dd1da650c85b30c22064c1d34745943216cc2ae81930c2111360738a1283cb0ac406f41e19b5611346d641c58ee611820dbc40f026a118203dc7190a99018e106821f07b101160228a230515011602282811445011650d8045033a067c511864e808b285c0db87b71436288c278874908721dbc02287690e8901165118a1b0ef606dc3db838f0e821cdc278874912aa25244a78a23087228644e28a1b03ca078428682910526096c4c481c5143a1bcc19c807b14260d2c10680c9142a1edc04d841d084e28bc03180450c9e00bc05b477b8ed2286c04d81ef03fa28523bac19d033e08223b8c20d03dd1d1651184390e8a14323b7ca230136227c3798327143a0d1c3b68415027e28523b6ca150846287c392894301fd1da609f8a1480c7288426c806307991c5e4688516838b28644e28a150846287c39288b912861e4407f84e5110a1c5c0e247498f4e2afc3d447459336287c2118a1487b7286c0fe813303dd06de50d809b144606dc5368749027e28520dbca1b0e8a06dc50c89c50dd6285a0dbca17143227144ce83db143a2a64379889f0ed206da3a2ca19138a286c04d8745143227143758a168e8b1d1450b474994361cf40f7474594321d24193889f036e1d1429b8a9906451dae0aa819b073d1da629b83228ecf30fc30d8c408eab288471383950bca38bc71f87088ea733dc1288cf88ea3270424f8a208e9f37541a38dd68e9b33dc3938cf887b728644e2899d0dd628743a2889f0de50f661ed83d88e9720ec09688308e930ce41a383c08e8f324434b8c928e8b28640db85370e2503d607a86108e5719f4395468b943219fc345474380da02ca39ec1fd14291cbe292820a8e5b082c2d085248e571a0c51847299b4636e2390c0670a551c5e29e820a83c7288c14541c5943220dc2a981c503c619f451847158e6220ec0df87ac8e231c4416f883680c30184517471385ce085c39887ac8e232a7c29b86f48e1f1c843c8470d9c5e38fa385c23b04211c2630685950716166413d83a5052d0f661ec8a2e835b068450c86eb153e06b2383c681042d1c1610a8a128e070c9c53d470198de321237fc78f15721e4237ec527097111ce096853708e628620dbca19036e1a042a946fb8a52203a37bc6810a6e154a37ac2df042e1cc441d46f38136) (ReplayFast.packedGroup 6 0xb86170840e923b287c48e851c8d3b050434e45818b0213324eec11106a1276e27b87a883eb18d450d809b026607f40fa49d983ba31946498c6f069107c650d8215014a07c24ebc215027e07f404681f6847b272c5098bab0f8a08f24eac07701ad274e13a89cb970602745c2463798e232144b041a3834618dc50d49c7909e3542437c7db10dd26fe19c808f064d18c63188633041526ee50e887b081d0e861d08ac30a7d26ce0a0813b058526c64558510935f00d401987929357287c108824d0091269e50880e712e1144650d86350a2124ee13b8c9b196115be4728e1887030e043c942f782220eaa01fc2ef007e0bda1dac1230add0a6e39383b50fda1d343a984c71b9509de393827684ff1c9c14d423f8e4e16ac645823f193e171465a85cb04fe0edc42785cf1aa223cc6b385e51af624ec3a744cd8e4e13324d2c72704fd170e39385c2933f1c9c11f42838e4e0a0a136c72704d90a663938298931f287c23f83690765009650f8a1506d60824088802493032714316898492f3049c1e7436b943e08240888a1f06d611b41a849778136284223ec47908fa24f24bac47d095d25c650880310b5925be2dc84b692db0c14278867892cf26743e5898886271f4c189482993d21f744c2476f993e139c27e876e8ad307bc1e5856887df19044f289bf131509a61f7826904210dd61ba8a228ed320a450b46118b6a185c308474594321da454f874492cb286437488e3041616e41d349638e62210420347478e8e285a3e0cd590f82356a4b0cc9d18ca15f24afce111c310c4613483108ff71fec3fc850892bb1d9427b87a292b728842a08ad30a91228671283bd1c4d222e71b8e39125a222a05fc99910c5028e05180bf0dc918ee50b85270c76145a188c3ef114107ce16f81f30a6e0c424acc9e90706218a44cc9e91131254e5108125116523a603988e892a31b6c3718518929716f429249478fce2612393ccbf040e32f2048c7270122250c61a4091812231324a1cc3f188229ac616488b9c6e222c71c42f58a122b4c229405580a2015417a405b80be016c17a42a59422082404c82a4862f288424b83168117022c0a1451f943e152c55d851e8c6f18dc50b493d831e062c5174149829207da49dcd8f1c7e368c7178db91202232249ccc1d09de28546248c4b032230b426749339436026c0fe83cb94360f2c0f745c189ea36d20f9c2df042e1cd441d41ed943607b452a81f28b5717042d58c911926322463e8a7118f521d650f899b08a5178643d87d310e917664d68a16804f287c1d7817102d6009c23645d78bae178225fc4bf0bc10a3625f85d884ef09dc14647278122313a2f0c7270bc1249e3938e1e89930ed46d88dca85370a743a687530fda132214ac2950e9a0a6c6a14925852a34fa427c2951a790ed61da884e853f373c14f449f93a6127c50c4207942a081c50848fb814223ea1fec3fd144120264048a1e835b068c0d648f78f9623da1f8c49707e10d7e086835e8cc7198c50a48218eae2082469c1fd1429190e3f186428ccb22c433244dd9442125c26e4143801a050a253ce371c72129c469488b87f6222a0f5c1eb143522961bf88a48a5f14bc50e44ef8b3a13ba2c8c59114212486509807301b918be3178a189237227c4488a13014a0c9a48ac99d1315244e4e2898a92230df41bf8208921f18d44c3490d8e4a26b4407490b8f9627043cd49019b9a0a7a47dc8fb143d1a5637486948c2716e430948ff8f96271441b48fd9422026c05b48fb8cd2169c2a546138b4a1492080c9ab0a3503be08080ef0c2523e60d0879691ef2674451c62d11450dde1bb83790411027604e8a1091eb284c06e8a4501bd23ce2eb85d891df114451048eb847a215420881911859238647084f5143923a650980dd148e0f0a473cdb511cb213c6e483b491c718fc31e820a91c336ac1818dac8ec30e541e28a208b17356453f8d5a8903162c14e442f8ec210ba09ec553154e156a09cc481142d03e609c813d041102e605c8a1081e70f6407980f908d9237e50c8c7b09fa0d266428c9a84eb28445cc827483bf077c1a48a2e879b0f3402b83d491b716d44a7860b155a183a1b0c3611431191650c853d0c8a0c723efc7db0fbe082a46bc7df0a7a12e246aca1b13d2082c1c1856504f11e2e07480eb04a60ac220fc41f0f15139e65084e718f632120f5c1f314a207aa469c3ed145d23466488829192500a61768028822f045c50a408b8112022c104488b87c20fe451082111256222a465cdb91c7e3734717829f11931c9c70e48bb8dba250428d48b58db60e8a459ca21086e0f32456ca21086e0f521f7c3ef12422882455c5670aca082a454ca1d049a0bc20d9c1b3071d229e03b8830914b051c3484579943e15e428448a3938a2642089c1110226152a178ca1d05ee292417845459442151c554854480db01b450848a18fb2000c108486990d2286a44ec635133a264244cc6411386264244bc99d0a2d225601e8210911f14b41dd83b09117000c10b488982aa183a440c73b0a9921f64cd89908ebf224420641cd9432074452581cc8cdf1d7c3374877929e0962438c20b05da1cec437c75f0a9915a6110855c889b15a422686de90d31ba430a4863915e00a64e08990804b00a4012816e889b11345084861942e044c08888608dbf284436f8a150062)))) (q (q (ReplayFast.packedGroup 6 0x28ca368ca37098a38ec71e83951c22163205dc0bb016a16b403686d080c3018450f4a7b9442273c39f895a85cb284417282eb08f229e63f780b894ef1d2407186fe94eb22ac23b44418e821102268c4d109c21e32539c229115529c62b284768093039407480e7009129be43d89bb12c32a6c29a47a784060f620eecc7d143207743d38960947728ec61f456f8ade38ea502ce37062238e22e1cc3f12be3102045c0110026022a14ac5c30529267e4cf82948b8b170c2e2438b933e1712142c38b050909ee1c5827a8b9b28142e64a6d940a3642504ca051b1d02460488a08934b32dc4d24a079896281a07cc08d01f125663ee895894bb21ec44f8887064e28440478a1293af297450d496d92da287231cc7c90c7123ee0d089d691830a2c511474d815223ea384c087012e1c221bcc3751181047e1bc811e86bf0dfc1af4263822e098a130c74104c1133601880e7031a00f402c43f78e9a13321fac3f507ee0ac2535c3390da10ea61d48a1e94cf0ae44df447790f61ffa030c0e901d61fbc030847707ea0eb231fca190c7e14f4374836081f307f407c46118dc61842532c2df0a5d298e15c83390e0514e610381fd0a71297e29e86fc895712ac26649f58446284a1fcc3f91c6d0e4e653827686ef28644e786e90725074616283768077072401d81d0939327244fa437785860ddc08f4a5d8dd2189c13c4a5b993615fa0b9c1730c6d29666cb8d9e8c5f0b7c334862f042d02fe1c180be89ab068410a84d494af04e41d64a558a6e20f2514c7b709e21eba051ca290145294e71c83c511da2032528c1970a910fee2f283fa948710442bd474d98ca12aa0f8c1f114351c8e2ca84c50e9907c60d081f08c5f1cd43918542872716fc31741c58eee07120b8ca1507260e5c0b7c171148605ba49cc939140d293e50b85a70a12066c2ab4a0b8562276603680b881f303e428a404981d6287c1b48477009105ce0b98c9a8efb239471f8e190b2a38ac1c88e3b07161df23d3c411000a27640ca43ad943e0ecc52e83ac88f71b6c0bf433d885611ec19e44af843607da19ec33d040a12ba030ca1f01d203ac03082b08e3f1c7c3d887928ceb0d6c3d3417389fa31f20b6c16d02e6045c229411f8262047a252c675094913b611180d683bb31f464d8961141623420edcc91192623440ee81db09d91f064938e2e87530ebc54483a88ea735646ad87c10ea5282e3bd841080c30454030485d90ba282a526ca1b01360972525cd4d0f19292607b80f2948f36e46c589011b3e12fc522c8e704f9290665a89a4947f38dc1348e38947b31245034a3b87e631023c6cd63141509d61278091141231d44f98c7104ea133c2084033806a00cc3c643f987f238e2386c5d51b7223cc480870c9197359c2e78a0511e6363c2f28da3119528e62088c708a1710442be43a5874a38ec262850a8efb1df42628a378a160e9251acd3b1a9928ce2be8580945b358c5058d8a92db26644b648cb91961d3a515cd9f11cd09de65882768ee310446388c848e1b179446483fb8e1a1d3a1fcc3f907f608422acc2df0e26085c1738abf0e3e150a245ce37140638e2183c5590aae081c3b8411f834a047a156c48b060d0a0e51085b7125a1522136c26d050616141568d3094532a6c1e04a278b061612512c7191101283e422852e93e332444f88c9293ef226c13549ef94421cd44f749f58de2002203cc3b3075e04e403c49ef92561522250c72509412036422880c936f26dc518471d8c5a285a31cc71d0c711d361c8850b0e9902fe3e580be93973074263496d8e4a1182404ca1f014202a42d38808923b287c391891c8c37186c46d495f8c36188c10b488983262222475cc91193520964ce8a168f4b123c3d247ed84da16123ddc11110491dc608b81708eab0b9c4b647538f76085a0fcca1b03f21dc23a6c38b074a1df22ccc599074911de23b847b145d1c9e39b838e84eb272c13a427d93ee249c13e875512bd131e4f789cb11d50a6e4fa89ef13960a6a13fc9f5139627bc13f429d93ea272c4f78727053a1d343a987ed098e371211fc9f513ee08fa12fc9cb13de097a506c9f70ea91d3e4fb874e899727d44f789cb0e4e132a2c2c9f50b0917364fa85cc876f27d41db40939396024a136c9cb13de09b2222c9cb13de1112261c9f513de272c39384c289d3272c27444ab939627bc2554855939627bc42a424193960902208c9ef08210a1e4f789cb050d16a64f785a8801727bc0058c6318f10e2e4fb838a874b27dc1d24a0b93ea35e2504c9ef18c1281e4f78c5e940b27d46bd479f84520b0a3cec4f10f3a1e7c16f840689471cfc2a3430789460c1c1ad41bb82fe06ea1d0ca210b6a247c1d047078cfe1c1a14cc1110a5901e608b851680c30ebc03083ab00f20eba141c9ef13ea272c14185850b160a62335c7750cd5280e134822b0fb128060038a2e93ff169443a49fd8afa15fe2bf8276921f266c48749fb93162b544a349f98e4a26ea08dc11b021a14b23e9c7d31229162e2c58d4493ef27dc5108e8513a23a1a4fbce85093e3a1a4facd6f13ea35bc3e78d7093eb287415e8d7093e7322c273437188fe04e41b88ad7131527c634281dd1431047e088811e93df31540d18c56905b286463e8c89105927b671d8d9f0adf38ac6da856e8e671ccc4ed49eb83ae08424f1c8c91c5d) (q (ReplayFast.packedGroup 6 0x1a5c63e81cd053a0f2452a41f594321ba4313875d03e72a3c50c81c1137e227c4e28a0e83831e74173867082270dbc36086548203288c2028a23020207cc21b843f0872285c5088281142a24cc509822314421cfc4d687250eba0a4c36081c105720b0c14b81f5138222bc12c84a310c6117433489df13ca12b4172883511061fd4457810b022622d443041c1944222bc3ae8a21135a1c9418c8a210e7e29743d687b71382070425143198df60b9433484a285cb1edc3a480e30f25044e089810a83e7288c080843708722a4c50c41939436096c52641019446101450881f30202064c510873f108a284c1728a67113e20ec4e04193944604040c942e5942e0a5e4d6879c84f71fbc05d419388721d7453e8a210e7e27044578545074218243344101942a288c4ac81010bb221142808433085a1004360819305722b043cb8a13011e0b920c9c79d142d04065118959142a040415c8339086610b420086c115821e5c509808f05c9040651181f312b204046e08d97058a28544d98d81086a13846a2893309ea30741278c2d186a1c9421c809100161d7414086c106160c643278d311c8e08a409183b506be053c50b8c651c22045c6398b990b56274c2678a0718de322c27385c50b960edc2e788f314262eac3e288fb194e064c12f8a4100da149c2bd884f017205cc6a880e501ce0ac413b8d67147e001469c8a090b8635346d1878d1b72362c4808d9f119236d42f388e50c86386410586af1c6213dc71f87490b2a1edc24a839111a21ba413d8c7d052e132c1d24193942e176424b87250a5e210431a84a903260b9c0e28a4e83271d2427887070ed20732080ca2303e625646cb84350bb2125c50a89330e4a10e43ae84090d82391c3218a17020218d471388630e7e22bc1cc89df13ca284c0c9806d0a4e15b4105864f09ee0ed453d87488327285c36a852f14ba210c55b838f08f60d6a080c75d0e4a190c1408d311b0213846a28a15126613d460e824f185a30d46e080910016285c632863518e616ac4e984cf140e31bc64584e70b8a172c1db85cf032601b429386af020224cc357875d068e2974509808f0ada0c9c05c864f0192030c11481230416072427b86948203103c420883f1086284c2b6864f0452082c27b85770e92125437886e314622504080419398ca285c6c084e11a8a13d436a852f14ba210455b85c30f061d1c0bb85a702fe19cc208855718fa064c31b857d134a15fc4278d39097a3534504878d1b46362c6dc8d9f120236d425f88e50bca249c71786d10902161c2c285830b02329c35186a9049529ee3a682e682031b744ef810094eb01b42544959944610e450c8a93142207cc5118959142d295671386d092b326b421a8a19087228544ac82c505721e7452a86e90c4e2a3c173875d0c9e2adc3a48229111a226c27b84f10782156416f8217110a24bc49a852f0e5628c429386db0416157c463863894ab0b144d98a1b149a06a43274959886a286421c89590672295437486270c7a2a3c193875d113e2adc37b89c492b3256450d813f149a06ac0d4864e94ab286c0cc813f044229343ae81a30089283e37b8ab692b326b43ce8a190dd2189c54789ad05ce1d74338479d8a52283a338cab70e9229743384665836e1d44207463d811e284a304c2e71565091e50c86e90eae167c357863d0b7218243a2879c83e7284451181f3142a091c41584371442199248cc6690a3d091e511843903e610fc21b8a17048e2862332c6650eb226644f48959010229d2407cdb5053d04ce16f8a54811b02340994247935a1d64510887b0e4a224439f86fb048d168e49f89190a39091e53d87ad0b6e0b9a0f9ca230872285450881f30b46285c4998247144629f2123ca210cca26b443d8725153a22442938247081a203c2788aa09267286c09f8932958f24946a84ac59b6e0a7a561cc6f047d2af60d3856c957313c43d4482b943604fc49945a3944610d450a8a1103e620ac21c88910eb21c9443d8a17135a1bec55b85a29057286c09f89328b471d6439289e90c8629c43578a750c8e22e42d785a283e7288c21c8a17157a07cc50c8a17157a189c37489ad0e4a288c21c8435157107ce50c8a210c4e1ba44158a8f0c7e07ca560c20512e92ae63ac887b11222ae4547ca190b6619fc5474abd9422288c50a8a1b027e29340d581a90c9d2ae655b86fb908a1bea55bc2e70e262ace27887488e5f1abc39743a7953e0e9a338c4f1078119be338866f04152abe4588a249543288416f881b103a2a82555c25b03fa07da54ec73f11220e6454e4aa98af605ca058c7c30ce6081c03680b0952f1abc54b820a954f081c0fe8a7e954316d44ad46a782fe1a9c350824a953b25741054a9789ee1ba4122482b944228641bb89cf0b7e20ac4ad473b89e21e8a2d1c5a30a4907ce51089cf0dd216fc0f9895b01ea1cec35744a3944227042514a9584f60a5a549ca210b7e29ea548c5b50a9129fe50d86270dd20fa2475cdb91b6a240453f41dd83ba23aa547c3a7153e1baa546c8df04ed186630b8619146112be55f880c826707f409984ae951309042674a879aa22a166b38a089507365c2c341c1923e0702368ce1b1c5639042ca839104f61b4414b4a479aa2359c2e685cf148d2a0614f84be948f3534504878d1b46291a53fc8e504f928ce50b8c6509fa) (ReplayFast.packedGroup 6 0x3944744147828e08221d2cc6518de2aa450b4379917a2082199c98b15ae261a190ca1301ca2482155cc9b13490a0e35789d6804f009c511425f909e2a1a10dc6e10ab9009e01387cb00c105e60bc8242804f288c3e5827304be28643208a17004e10dc51089c3050a370427e8c7b183a093c0488c6518e6322464f800b0b620aac69885c5087e351427085cb133a391c7128a691ce228540c8898b13121e6c50f8e1308461d744e984ef147a31bc46f89a5109e35446b385cd1b2e13d439f8a110b9e284c406808f11e60a0c5098a1914221cfc3208a150d961aec10d81fd14be1e6433182ed05ce1ea43d684fb09d6227c21d82428507329c13b8d391a9a1e345368da31b7224044648e2f0bfa1d3c71f8e3714a60a0c0f942ab94460a02142c9e90fa509ce21c8a2284c7286c0fe8a4d0136068c2b4425f942a009c50883db142504061498100848f359c2e642459b3e23aa0fac58109fa285a0f8c86d10d609e20f2cd4509c2289a0e0ca110dd2081c5538aa30a3106e6199834b064d009e01387ca810b31bc46f40438502288a013ca19142a010c5108a23139e16fc0138439010a1ba4320832d0c7e130448580770256284c50f8423038203d412287450372085c27d8115000a1cd415581e51421070651085dd0d5e0bb41e341b9943228842df89cf01ea1d140dc821706ea27bc1d74085944610e450c871d142a286c09f8a19144216fc4e7890b143e284c0528a17050a0dd450886d70eba06640fe82210ad212cc322874909ee0cc2021ca191446009c1318a23086a286401389c5151609cc4ab8043104a070432089891422286431e8641142a287c5118423104a111c4e28a17063207c43ab8247010a18fc52f83790d56230c12f863a83e3286437486f706320b9c50f81f10e92227c50984f1042e156400283e105620eb40fa82d9137d0ad616f862104d5098e4e2871d0f02262a12fc2b504c507d618c81f4838328545118043143e108c21a84e11432009c6a28e711516391c1398dc109ea30741278c2d186a31ec048800b143632a409f82810eba34c438e8a1718ca13f463985b119120e2c64f85cb1482213c6a88d670b9a28440cc8a4d13a608842678045140e00e4637864f14262eac46f81110f8a097c13b83af077a0702021ca23086a009c545827312ae10045118a19142226644e28a17050a18b402186e907de0c64190875c8087288c50a8a1b033204fc14081fd04421d7452686f7008a07c45478291052600e455f82e704121ea402184f102d6156401a88c50e1d0c8650c8a170c5a271437b82e70e9213c427b82170ab21934463892f118a149c140849b095109ce1398a22860f224c4e686f9001109ce4ab8a19142a009c21a8273138a224438e8759142e07c4110819914210a1631689668383384c50f8d391a9a1e3453685d111e6283446489011b7236946c685850382160a139c9e90c822714412898a83e32a3c50741b98a7e06e43738216838331ec5198a188377277c36e8518835b0a141394193906e2afc41a406180c228420c1c18313aa0dda0bbc25b01190406148819280c3009c50a8101030606640c28183086e288421e8431143e0dbc2118a17067a284c0478061078601dc1bb811f00ea193a099c685060d01266da877c804f28540248a1b027e009c0808a1f06de108c21c813302ee20ac50841779436285c4bb8a110ae61e840d18221035a0e92099c4431122284c0f8875d14421cfc50c89cf0266286c50b897702ee2842099ca2902662ada0bbca1b0ae61e8411081ac80930124013831a8093285408080270092285c21c8a7d14421cfc448899d12ba1d644f4863514e200a2024ca11142e18d450f842307520704509808f086610b40248a17133a02843ac849710f60c3c18a86c10172036c4f4845900da13ec23b81bb02ee1a7c3528320838310d43ac8497143e0dbc50b899d0872070432a86c08753285c50c862706321ba41d28a21139e0ddc29b84390eb2224439f82e70f5e13c437a43a5943210e421a875911222adc4e286f683e70b9c55c41e5811e0792089c06d0171009e50a802714360a4c148813f03262842013ca11142a040450f836f0846009c162864f02220eac22a402794fa009c5108101142e10e40f9899d1442287c50b8113142a2884509873f0b6a287c5108423142e1b0431a839f125a06040cd83a914ea04442b6864e82271d7450981c1137e044c44f8ab708e60c320f9ca1314320c641bb863f0dd2189c29b82e7048e2adc0f98749113e297454d84f114ce1b92013ca11142a284c04783b5142e267401382b90202287c50a8423086a1d74219842d142601240478a17087207d418c83a4876b286c2b981a90356193a1d2c2c513660e8636083b50c9d0c6650c86e90c4e2a3a0fac79d05ce1d2427882df078214bc1a389d8804f1d7408084f51b2e287c5098439142e10d44ce8bab03ea125c08984e1185a07043b38e131b82287c24b81131b0210d46a28c1d049e024450a836f084631946398c350482133c5038c6f1916139c00585ab11f6329c52082950b960edc2e788f3072a10442bd8a1702e609dc4928d511ace28246d18db9120223242f38747133a1f1414084090d8234c472383b51a7218d43278d4d0ada019c3c6806d1b1605fc6cf82071b6a009c5cc88e5022e386453a8e310cfe))) (q (ReplayFast.packedGroup 6 0x167c03d42619b1636942ea88f30bca20a43a7421591ca06665418db680ff284c2b68a2300fe066450c821500fe098210ac4f70d6228544408a108333286c5118215142a0664508456d929e224451187650e7e034c3d1828a84c3284450a83db1425095627b840c80ff159c03f84e313d21f742b388030eca1cfc4488779018a253c3d7407f810601fc357404f809e095413044af8a6e21144e287cb095e23fa283ca1f06d2131e50f821108da1c2a24fca23086e0dec20a4463943e108c224440b94220ac437c821087fb285408a818902dd0e1e2638a148707127c4e88a20865b287404f80a905be1f2c299425d8f8a284a05fca130f960e241c3809906de287c4cc837b1442119423183750c9e28542b980bf10f622642b68a18817f11941c4838701320dbc12e828b143e1d741ba82930c7228542b9837b144202fc4ef89e50e7e27041c1828108161c944cc85a308c618141fe82e70c5e0cb41aa838e84bb0dbc50f837b08c60864235825d14262af41438a1884bb086423587cb07120e1c04c836f143e1c944cc837b1442118c1ba806d0c7a01a450b896d0a0e1a1c3a683550e0628543ae840b04ba284c30282df05ce13ac182462189f61c1406b4605933218da1efc091183a093a159c7b905650b2650e87cf0591084e1ef821289af181433a433b81fe135a170c33b0c4106161708a1c830706140c143fd87fa28820a5c14b143907060e08a1a91631f345384855869e227c39f833482e721540b941f3814207ca1dac087076915a65278a1e88df22442374201840215a23ddc8b10f75066e0ba819a88ef1f1c23b4345868a2b024a8c7cd14bd168e2d18a1e8f931f24557479d8f3a28720ddc1bb14350a5e14b8a1c929b0a4451149338502288a497c94d139120de3e48a248faf27e450e4385870a06940a7476f931a2b3c4c3413d827a28621f1c3e314350b0616088368113176c3b7406f811201ba344c2050d110e9e50c83a70ab90136110804c890b121450e43798fae0de21aac33f06a90e6e1cd8daa8827020c04b89c10825245600c80170329244e00f801b032923ae43c822e91d300d405948df929e13e451048c594de2872033ca1101ca019c05c48c387a2262a45ac951143505a60b48a14914f287c457899b0ced225e14f8db51b6e13d46c1858690d708b428947a7939628523c4c9c110750f761f0886a87a728841eb8a6107a5084e50883dd0562225c10287a68293084c04d81fd02920a4414987748ceb1b8c301867488df227c23783268e1709341d6439b9b5a238438543978c6a266c4c64079943e01b4035846d00f103ce3ba8514807f0e6c08a839705e200fc3c440f181e62924078846c912f25c42c8846c910308840cc415b82ba056c05943d9943e0d9c1ec835090fb03942c842ef943a0ce403482ee90e314dc419486b822e0d421f1c3e3156209e2431c9e90fba204e2238ad51025214e31a884b9336262241bc069157920ae44889c10e7e1f743a548299c7e38bc4648901104329646dd480d827e177c50d47d5885a10cc3f747d39096214c51847bb8e3622023cdc09b14c51e0627a8d828efb28844a7895a8edf191c15f469f8d3e092a0b9c17304ed1db644884068ea301b428b4747914e0f0a1abc89106ad1cbe6db88e48e4318d443e471d912e285a2bac4fb0f450cae2b3856505da082c19585748df301ac05c46e58fba21c236bc0690116030c05c406f80de1c8236aca1f08460bde17b8a1e8d77266c32689908d5301a405c46a58aca1aba34bc99b0d2d1a8e31a820b0c9a169439746978fba218a34ac20304610b8613582e08d1b08e4093872e8d130d141504671942a108c3dd466398de20b4645876e850f28844a78a9282e7274c2ce8c35147a31c41438173142d15c631984b88adb069c2b68a1700da01a436a432d8e4a190c3e58a230f260b943b680e309ca09cc286830508c60e24232846b113e026410e8a13064e082c533857108c2205c135806d0ada28642de86e1065918f603680690a5d18ee1618467114918de42287cb1216270439f874b106a227c533812d825204b42974621910e0ce433245d9944610dc1bd850c87fb287c050891f0bb20ff2304c59f0c71135e229851d0302135a2ecc1510a9513b61d289a4895731f4255417b942601d4276416f82de28520bcc17b02f116161ba836f1311160e1a9834b127915fe126865c89d3284c5d587c509d115a6344864a8aa3288c1b384370829079669881e48a8b28743ea868c867f0cfc5084195832a2852026c07701ad011e0268047039509760d1863504b914fe4e088288857288c21e802d0a190a8621582a0897b0ae44a3443587a210d2256c763115511de3ac847684df0edc2e74227844e09ba254c4910fdd128e09b849b8cba061a0cdc19b074e1b9a24ac6e104d512163e389a1108627e223dc99d078111ce093895a862718d44f48312866718d44ce8332888f190448943ed9442049445642dd84460b721f3c3ed07ce28ba12bc6351229095612b825488771f1c37d44399442389c1ca8484886b08d4518442f885e1d420a5c3c105be25820a3c14b028d072650c8223039110463f88a3c8813235c10544058dc21462200c0eb06c90f1e723859484cb15442ad8ab51431095e12b82648393286424b812503910d261a48276876b0bb444043a99426) (q (ReplayFast.packedGroup 6 0x1b42aa43a5942e18d425843779b560bec6d6436d8a3a2a94290428986ea14fc4f487dd05110d8645e87390e110d06139841486531e2c1f283eb0fdd05560a88154864b310461f8c91192627c434d83f285fb2aec3c7415582aa12c2167c7ab060a110208ec11d07a90a3e29f8a208513199c51041cf8f46073c3d54271889206c400e840a849b1d8c1ab4249942a26bc3ca842502d108ae2ae812b09bd0866511813f11bd07de511828083df0ae432a41ab8f96201c50e41a9925a2a420d0c537108a20f20c6ca21139e1cfc2a4411986a61fba07cc3f50fdd03660d08085942e319404240c9943e04441b683ae80f326b4341885b126a08d2031c51300060e6a02cc2210dd207ba021c42504e61052015c0590d86027435c86c7027e01e406c80cf142628440fe80f91432271408c8063027e027403c8567142628440fe80f91432271436186ad0d721b2c40980c915aa1f443e1880707be01e45d58241127231d45088b9914261f144e58c711916139c00585ab027e159c27682951a8a1d4c2e5833903fa370406c80631ce200ac361809d0d96032456a8e470086262c69887e70f960b9c427891b1b060e3c6cb88111b5a0e945238d390492063428a4119943e0a2c46f87450e92070c50b40f98a2a15ac0cf864e8193113c3b7407980c61b0c36580c9143201e440981190292285a03cc13f143e00ac51085510d861ab404e8a110d12284c5088339143e0d9c21184490816007412689ab00f2120c05c87d50a19032650881fd013a04fc14882930eea1454509406f8c9a243a031c063142223ec509406383521b2c50c8063143200ac510837b0aa21b0c356809d0d7204fc10c856714260c9450882b903fa299c19c81b905220d4c0d5825b142e07dc36b8319041a032432780f911fa16441af827300da084420a80bd084e11a4342825308f2123417e832880c7018c0378119138a285c390406f80c628640d486c30d721b1c508806f04561b1c36181a91432018c0378a110f36018c0d488ab0e361cdc437422b84161cdc50c871b0b3e15341638339142e246c18c838f138a070e37b82e680df184c50b4063805628841bd8551013a04fc50f8463084611fc0d8801d142207f434481ab05120a3c509825b081607dc1a0821f041a018c1ec898f02220b3c0378488835700ac510837b143e11fc2a88423036208ac02c86c30d721b1c09f88df0eba1d1455b83ab113e299c50941a9942206a447d8a128353284c30280590d861ae4363813f077e28640158a2106f604fc0e1827304e210541b081a90356193a1b0c4250eba07f436186ad013a04fc0fb836100da04141bb83390ad90d8650b809d017a12cc1b087950f220d1c0658035016a032453385650c990efe50f88df0e8a03e41d5c02b14420dec50f847f0aa2108c0d8822b027e237c4488759156d0dde0648a670ace19321b0c8cf0e2d092650b8c650bb1070e35c80590d861b1c3a280f90aca159c32640f98eba2864533889f156e271437b8a16807f28641b08537139e16fc3a280f5042e19a439a89168057284419c8a11097a287c07c841306de108c09f802b03520a64088812706a20efc43b402b813a28440fe8413097a287c07c85510d861ab4365813f0056092450b803f001a193a01fc2a30412096c0a181f708b201dc0e183768057287c1b7847f084627041d583ad142e045c31b802b054600fc44e87f30e3918de04e80b300d2193a25ec4131422016436186ad013a1ae436386cb097a1b0c3658697142d12f645789c103fa04fc3cd8339097a0a44149875d1236113c12d894f142614543a287d10ea9104e36186cb0c6e270450880f9142207f4361809d0d721b1c365813f0a7e251c209876f130a1bcc08c880705220a4c44f8a1704aa284c10580f30cad18de50f88af089e1dba07cc42303fa016404e813f06ea22f445f841504e6284c4a6829301f22a5c0798a1881f3087431f877501f1176650c8c7b09fa27f22a8c09d142207f44d38a12829319344cd876e80b304fc0a48a2100b2108c2a844478672102a0d8c449098d067609c847f088d01660ce8a1f00b2286436588130361121e0bb82928363284c508808d035206ac327419d833a28743e5419d943e016450c819d10da06c45088291052605dc50941b1938a06c44cd8a16864b1e6c50841e3884a17620d8c2bd0232016450c86c30d5a1ae4365898d117219340d881e3019e2844379889f0f861f4417387490f56209c3008324889f266c50b419d833a113c2438a1f00b22864365864d142e266c45144878432284c508829102ed113e10e8a13142202340d4864e833b287c02c8a190d96204a02cc059033a067c327418d833e06743274059813a121c5084023831a00f4073803100460162197c34b065e0c9a0a4c149089e06ac0d4864e889f284c0468a1086870e2416141498d861ae409f8639143e108c0a4837505220a4c20a8a110cd6285c3cc827305161d7456b809d0dee1cfc17387ad113e060a0a4c34302922842029c053089d0d0e35c86c30c6e1b2c50c89c3128e0d0c31e4675841200b414c4657943216f44a586570ab918f61458a1d1432270c50886f30eba227c50b873f0dee1e64173838e8c7322bc36186cb142e266c3b746378d8615942b382ed0a7d1816511828a8b4714cc03680b28adb284446980b680f7) (ReplayFast.packedGroup 6 0x2741b784230192227c3ae8a1314ce28744e0800d02fa253c06a873f129a105414082930c9e0184088825106f205bc0568a1508462874030825106de11542338675024e0f244ad8549076224ac0d48a1702061e740f940ad864e0d5420781b708c20b944208105042e082c067861b02f202b40578168820f1f9c3ee87cb06ba2874067894f142621544df40c98eba2704511803f142a0354006828b0e7e20c4083894f08461e8c09480cf0b6a0bb410582590f7e04b41f088d904a20324327417d94ce209450e41558276193a096c08305ea1d72014c03f144603541b7800d138227a42b28567112222ac256832b05da00040148635142d00a601484230d3a0d04128873f0272237417b8525091216d4094c3d50e2903561148a23001a193a01fca23001a00fc114864e807f03544be8a1f0e7e288c4e0803f10621d2c083875d05161eec10580cf060a1edc3d881c5142d00fe01f80d513d2288c44f8a1314ce25a450f88af143a247439f89c10eba0a0414587250dde040c4a78684807f03544f486b70d8a25fc50f88af0e7e288c00689c1084a04b444f8a1314ce28743278389142a253c09d81af082a05bc0be803f0d820e14094412d9446003432780d512fa288c21286ab12fe25a40968389088604ec50a412d929e1cfc4e08a1f115e1d743a583d507ca19a40aa8916825311cc29640d5943e22bc4e080d50f96227450b41038f96085c16f832d025220d206aca23001a0354114864e81ab287450f809d01aa1f9c3ee81ab06ba0ce4237825481ab22bc4e08721142d022e121889f0e8d02060fa84aa801b1d7451182810102284c06780cb01aa0b140068a1d0f960274145873f142e18d44ce879d04aa253c44f835508de022c3a4871f0b6a0c6455e807500da02ac0bf810311ea1a7a040c21d05da0b140068a1d138202740408969144620dc096820b06aa0a2c39f8a1d0f96253c2dd80890f7e06040458a16825b02044b4821d05da003450e87cb106e082c186812d142e0a8c511828a854702242d0863e81171e740f983c081030874176800d143a1f2c4e0889d142d00363ae808111221cfc040821d0ace0bb43ee8a130582286444c81390c8227a400680110546004c4e088310f1201dc3fe808b04b6285c232821d0dca09441774465943216f437485170981020600680110546087404e8a6306721cfc2378a130582286425d80770a6e022c2328457142e150450b8a191446020404180cf09421b3c18287b70f6207141638a148a8318fc10e82ed143219044e0868b0b6e1acc35b88f705de094417a872c8977284c16084ba8263285450f811102620bdc2bf816e8a4b287c1a08524883f107c20a4525922e15041f083b28a2f176c29286510a3113ae2c485c08943253c54b44998d3a19d21f4c9ad09410ed63e589c507710bd604b835d07690b8e28c8aa307d10b1e21181370a1906666c185890331071650f899b115e229c10b8abb0e99026650880990d5106be09d811702220bd4212850d038a04ec08b811105ea1094140872506820a2c3ae8a17135a06bc171888705ca1f2c1e0874d115d06be50b8111045204ec140811705ea10943ae828b068226b439f81af04520abc50882c708de09520d7c499142206bc15c89c109d6027c3ae873f03e513ae457846f0e96246224cca17084a24fc4a087c9068226b408b873f0a2e226c2a5877714ba1ea416a879d0932149c27b820a893314bc40b826b0ae21b6c105849909d61a3c317454b8e4a26b417286fb0cd2152c4574517884a0d0439f8725135a1eb41ea87b10eee1bec10b874d115d071603087ca835f1f2449f8941142e26b439f81af135a1e74392873f019e1ea4173874d115d06be1058631020a172428b852f038a06bc4fb87ac8d6316dc0c642f5942e26b439282f487ab0f543d146ad8eb22ada311cc3f18822454311848a8d0f1bbc33246858f6e29da2efc5df0a1919e61bd847484fb389c6d185d51b7623cc480827d119223941fd8db50f06144a04ac33f012a284232bc9c110a519563ae828b0c7d108621080030f79192e09c847f077118fe1738305129e13c433c421b944604dc24f42019432080410d835a86270c4c56b82848c7b288c140463981821da231bc7cb04ad11c650c849708e1118650e806104a211821e5c13f079518ce3318a408c4b3194331461f942e26a43e142a989f60aa419a449594320e9c37684948c2710b42198a2e8afb1e9c2be445b86ea0e0c22d83b88bb327fc50f45c9942e18cc36945c790d60e6a2d1c73f129e2572267c5c70b92162c6a8441993a6133a100c7b50f66080420c864a810b0a4414980848b231a041d344f389e6288c148808513a624e2279c00f001a288c3274393909e172c6a883b711950bf617e84f283bb077413b408584b60e4c33080848adb30d451e40d99482269406c8ca686db0db450f455d915e14fa2aaca1d081e221c2d1455180d214aa290c99b07e21a5c510401f803a007c00c8a1f08fe141a17ac2f5143d03de10180f712e1147636f8751017113b650e87c7081d139e4488737106112f66448c9e889f24c449b8a30888335142708a4a882730fc620861f0c4a28c21fac669122d0fce48f85b5073d0fae08b816887cb1cec38a43d99b5636b417d8a010fa50f5607d87ac877f288c14543af842e1c1c29b867a8757))))) (q (q (q (ReplayFast.packedGroup 6 0x19da0cccc7d033106be0d7810a8727094c2398a4107250fae1f58580887318d44f4869683f707ec4db440f8572103a210cd831509103e23f88f8846b1e34222403f8e7e00fc4ca8683046a105c0ea8871042d025e50e87cb012d089e2498353044d07ae56381ea880f36ac1808dac880334e41f94199947206621feca391485065617f819487e70fcc2a543eb98ca142a130cd8304c10f862d3851e872f22bc1cb43c3946e391c26243b3814202a406081c48743284c03980e507850bc650b89ad017a0fac2ab42dd8eae167214fc7cb13210a3e6cb84f51b3e36e46da8a8083db149450d41eb950a1fac2304199990a14ca0b4c493091a28ba07ec741071d02961ba8367051d027616e8a18812f11ec50e407b942a108c1fe404f80da0272020c121116500063ab80831442167404b80010082013c128807b143a11fc1bd8a1508c60eb421082f1142101ee0208a1d08fe000439b87e3010628841bd807b0eda101c509889f14ce284203dca190051013e0208a1d009e227c4488a1314ce2842027c7e30eae1cdc2a68973012e1d2c173838e808300040208a1718ca025c14087570b3a384c39b87e30106021c38c807b133a25cc052814d05be1edc1c78b9914221edc72384f51442297423787930672285407e8d8104363104616804e829b20ec508889f112229745098143937e103a052c423142900066328a17012e010465382810eae167439b87e30106000415c8a1d09ea365c6c084e11a8a34c42d4899d048202442d5838b0b960edc2e7879d05ce391c2338e1314420e54713838f175622442008dc118de198c4798a410bca271c5428da31b7224044648e2f1c7e16541c88a95146e131421c8e1911ca36d46cf8d8b0f1a353469c8a8d058a2884149864f0246126450a40978502010450d808314420dec3b38097143602941628a21142a26cc1d040a58632285a04bca1718ca0c6450a8423043630b40148e470eae1674709808308fe28746c08a11173213d4027ce2714420e542708d45194e34c42d483df0b560e2c2e583b71b2e173c1208c35147a198c52089c7150a368c6dc828d0bca284c5d58c1d0f8a05cc0408d3903ca13442c38d8b03320a7c26488c91c3238bc21c87870e4501061d987370fc60a043ab80831442284c0528a11008204e422a845708fe285c50e879d0e32025c39e804f09aa0c640f6409785ce0e3c1aa814b142a0b9409f84f8808328443f18737142602944e282810eae16740418087008228443f18737142602944e2875700020ae419c846f10621d2c03b829304b6050c0a68a1702d20004149825b0eae1cdc0418a2106f60ae447c833908de18b418c809703d505a6173838e8083287438c807b130625ac020873d009e13540b44041943a12bc50982e7071e010409f8a148767284c5088a1911f628520b4c0590dd6285a027c13f142901061738a1d14420dec0b48a5d08ba119c14984db05ce02940208355009e1e4a0b4ca1d0f2a103c02181ab05bd013e01a867080832874510837b08ba01042118a1480831434139888f0356156402083e10472013c1d9409784420e3c54782e6801f003c330810a810713ac1498a11142a287c1bc8a1d08fe0ae41b7800102d2020c04b835c82d30d8436a816889d7021c04b859f0b39038e0718790833313ac0cc45bd929e276a2cec71b0c85162e4068a148aff1f14049811d14820aac06c8ca7190a023460d83408af711747384553983a0caa256cc2d0959152e54284610b163532132c5530bf609922a0c5db12dd017e511864e80bb017c02e432b865628f45038943083114ce6328a17127609dc27e8c7d0a15016e02d8055079d0fae10383ea8a2f247c33482df0a52145a292c00d0a2114762c081950a15047651e87f10239145e50e89ad0a65072650c866103910ad64218619056911c60d284708803307408e4253879620b202ec25300ba100211ac23510a2213410b44ef8e4a21ec3ca44e791221ab226fca190dd2137a26bc4370945133e64282aa897b0e0c24b885289771824105434994720d2208ec11d147a281c4a18a88895b041461a8a07095730745444489983a0d02083c5a9020d04b61e483cb0b560354096447387920f2c2d5882d0259119628e8a168127041404944619ad22822222cd6914d9110e6b485cc87e724946a943e9909e133a13bcc9d04ed0f7e1ef8c7287cb0f7c63a400b87be002a048c09118e50f2e0488c74879302440054387870e15ea1a0c38718e10cae4e984ee8483274c2ce411d848213ba04cc6f109ad004e0098098808f28645108047023901ee04b807a861b1d644584061917e018217ac3e914390b1e1638a2285531f6c27342a387e6288212cc87d142107d64d488ba835306a451041f38502288a0dbc877144106ae04f81f280a309cc154404f80a2013a0cdc19b143105fe31589508207028431c40c9994e274c2ce809114262eac3e289390192267c5208103183a0e1a0bec7590ffd05a61778208820f16ac083415583fa0f2a096ca41133d041e319899e820b09042ce410398ea31c44f940d5943231ec27e84bc8193002c63a85aa815f284c5d587c5012502b639f878881031114040409d94220d1c05b400d801a2842030c5bb10ed00fe1ad8a31128a1eb2014c6c10f2d003606a8107144628540068155144600fc50a80290516) (q (ReplayFast.packedGroup 6 0x389c6328c6f011a34e42208d8b1042367c48088c91c5e17f41ec8db511ca1b44240858703ca1604285823c87b3109c20e8dab1b5a0c042bb83d884c3368c2ea88f31b06389c6c582611042367c502890111c22912218ca190c4e115a046ca8d09e6023465341c9938a1f7435d41498c6a0522039c9b90ded00ee50c8223092e049409b84370392198403980750076006c44a41af8a7a20c20d2c1a5035d015e50c8c7b09fa133a029c05700a50f8650f866907c20b9a212c4250829106e20d84310829062e272879082db28540c5820302d905c61128137086e0fb42868427065101c61b38a15026e04943308797093201c40b8444792760fca222c00b0b5631941ef44118db6153a12fcd311a8a138412f44058db602f21f9cd3908810d163dc87b7099a280a0fac9e103e90436213834482171bb41ad401d943e26b448e86690949006e104846b021a042a00bc01d0036005c508808f088d03de6a28ac701ed0e5e69d8d4d10b90bf627087ec831f1b6c2024163818a289a08dca11024214b408d8a0b10c1058610e85270412218434841039926040c64840c5813e02843a940198032288c09b8a14810b287416f840e803300643f187e501a5006650a804914460fa41458a111426023c27d80c504460e845cc8241015e02146a2804914460a4c17e8dc11c8e365c7388a211c4e049421b80b109ae09940f98e110bfe17cc27b84f10032063c69884b7147e171c270816106ea0df44298163144212f425d83970799058e33589c51b0611520b0ca1114462884112808f079a1434248842702c6058413d43e9915e195a1cbc21d12210bf6511863513d21574144852114420fb418a831f086e143450a8a2309f6109c50980db044a0ca2147c7e5029103de2708a8481c700d417e40d98c9a0ed2069c5ff09ee1a8a062ca19138a18d430185ff09ee13c454785410c8a0ebc1ae859f0c9a1a6435140b1944610dc1b382c68153270c1cb408588220caa024ca2301521b04511828b00920a1c50c4049942a02a450983f3144610dc1bd8a1108ea13845cc8241175602bc08e83cb01aa0f242d580d9052a34c41f48d45138e091c6e082c7010a384469c8d4d0f1a11140248d45142202a45098a1907e611d46988a2317562e6412080af023a0dec0428d391a9a0f2c06a80d9138e13843c68445086e0b1c70881370eba03141e485ab052a0fa41238dc11c8e068c4d6872501c613d42e888f301ee299c19c889f138a034c3e586f50ce602c4400803281ef13d47088d811b1636946dc8901119213d439280e3135a38443e5879d100a229c2f38e271c5e38fc2ca8391152a28dc2628e3b1c5638644728db51b2e367a024cd831b16365c6d288211b3e1754480828d119228440478a1d14ce0d2c19c8a2306f610dc1638e110152086c2138a19026e03141138dc11c8e068c4e280d309e203dc45385e71c4e38bc07b828f009111d6511828087e70fcc511828a87e702a40d185ff1432180c3038a8f074e1a0427340a788ba013405341f590fe07d21d5c5310a4615c211fc48b0b8e08fa147ca110b8e144c07385a70cfe02e436f83aa848b365c1f98d8b1b460a3c12244659c220982229cc1d068101c6038865c84cb10dc09b8186815302a4510873f1382253c2ff895a81f721ec27640d39432189c29b868104c9033e2478474818b109424f40a9942a02a4232872514460dec21b821b03e60b1c212875d01c6129c2328725144610dc0f9821b084a0dec3ae80e3058e02a44d680c508ca1c94511843703e6086c212837b0eba038c16380a9135a22bc06784970f960c5c1f682970935033e4578e2708ca13d427e8725144610dc0f9821b084a0dec3ae80e30c0a13841638e111a6235140548d811c8e2e641208a1118f61f2c2ce897b11720a5c4028a13175602bc3e2808d023a329c06483cb0b9603541db857f138e2a142e880cf112203ea067cdc111e617942498a8d1a7235343c68d8b1b4a36e448088c91c5e38fc2ca8391152a28dc2628e3b1c5638644728db51b2e367a062c4530dde169416f840f0976034c06280cf09c5129e50c8497135a0dec21b87cb052e129c4578676894f1c944d6831707da126e3a087d90d7e0b7c10b82e70a85124e60e834081f722ac2f040e381f6038a054ca15144610dc27d821b026e0a4c148849b0926288c1bd8437058e129c05444939432049426d446594460dec21b8465058e2852232ca1d144610dc27d8465143a129c50a4465942a086c09b829301520a442758a188153288c21b84fb043604dc149829109d6288c50882b9067211bc10d8425138a266c31a84931426119405486550dd21bda275c1250936136e0c389f48937284419c815f02c6058424d44a7892622bc4cd86351426119651182b90cf211e421b837b0436109c20e813714220ce404782270fde02e403580690c9e0484296811b079a045c232821089372294152449394460dec10d8427083a04dc5088339091a124c509808f0fde02e4034864f024214b40b281670b59103e29387cd0a5d00c6031839b006202c207bca11091603dc253403b8076126a1b4c369081d13564e0896689a322bc1ae865688f7290c2994151830205442a44461986a047208fc11f0c9d117650c89cf0d15115e39583a682a7054c528443f84e610fc3d64455994e0e4a054c0a10152) (ReplayFast.packedGroup 6 0x285200dc1b9137e1b040148291003611e423e826509f600f4068821b081a074c23483cd13d5015e0868437044e0dec15c80090582023c10d805f00520a4420e800f08f205940b387dd04f500763ad832305ce062a004c28b1432032c0048041003a284a020c9c50c6d00760048a190082012450a8287026e1cfc04788af086e0dec140875d03c6253c3d188550d0a2244533801d052e211429487cf06aa0bd200ec2c70039010600489ad00ae1c940208529065901065108a151432189c00489ad0e4a04dc0f1801900821b7404687b30db60dec21b82e70b4e02a41638508815328640cd86ed089d0236103813714420a043ae808f0dfe1e5401a83470a1e02d424f80e914421d741498437044e0dec047841d084e0ca40b482cf115a0d5409082c2808300244d68a190c4e01040048a19135a189c3e140418a0a032c0048a2100ae28543928281026e1d740f180a91b82286400c862714420a0409b875d03c61c941738795068e13846a28a1909fa31ec12083c90b6234c460e832b079603542e285cb05260dec21b808f1c8e0a440bb8ca714823194637808d048a23dc0208355058615ec2338121079a046a020c291144204dc14081e305ce1bfc1bd83230f5613943a0864d043a0584327845f008102a64d68a190c4e1f1c43d81f501f618a427786650f6a12cc2d3849502ea02c43fd40578eba00640048a21142a28640658281026e078c19c8057057211bc4d68627138a0a7c37b8319156e0c8c17386010dfe1914272864c80af1ba450c40098516286400480cb0152012450e82b9067211bc20640098012284a018ce271442391c05884648013006450c8a1d02da0a042708d311b2e37043e28a211a8a360c3138031025a015c5108a150162384410d8e471432032c50e8339011e05b4018802b194e0ae42378437044e04b414084e11a621d746cb8dc11c4e35146c1862709fa31ec00b824118ca0f2404885b101aa0e2c52085cb04be0edc6d185d511e6002450e8339057211bc0968a190eba189c18c85f50bde164455b40098a32081c36e89a7183a28fc19585e518de27145468d390882362c6cf88210011015e73889c51c8e1bdc50a8b99175600ac05882410126047465380c91c220f2c22985cb01aa015c54683b704be34e42208260825b1ba450c4031838e032c50c8627143a28843ae8281142a197c19c8e47016238440188a21143a1d7414982810522071c50a80b11c22391c0658a190c4e197c2708d3102da365c6e0808f086e389c6a283391b060ae41138177043611bc653853b002e269c60e86dd04820cac51f8c650796198c637812d148202342e5825f1a720edc6d184410baa362c4798d9f104227142f28008806339c440989c513361f9c37b8c1d08de360c2708d45143213f463d824f079216c46988c65012203542e285cb076e28740b68d971b82023c71383390c4e005c4d3832b147e31bc02b825f1b461c3419d822d0061002648088c91c5e38fc2ca8391035a28dc2628e3b1c5638644728db507b2255400441c78dd228620b6ca190196189c0b685670aca07220b6ca151432218c148848702da032c31383e3138a1bdc44883190bea1ab20b6c6e91431032e509828b14320a1c065816d1432189c48580490502071c3748a18838f286431389cf0dee11740e1862f0e4a1d740e38749113622344a289070862250444280fe82db28640b68286838728644e7845d038505b650e833901962864313816d07d21f9c23781c70dd228620e3ca19139e117437b865482db27a450e83390516286406589cf0c4e0ae453380490eba11bc42a830503d2241c259855b074e14dc35086550b4e286425986270c3e12c44d1820081970a2c5098a211432189c0f9816d138a08f44b3875d00320dd4392899b1432271404784370c4e285409b80b1084a071c1ba84371432266c50a8137084a1c9431386e906da12bc19c8375086e04dc21288b70f961c944e2808f05ce1bfc3ca80350fee064c29e86af0c9a139406586f508de2a9c16841c7838e169c28486e90dcd071e3e58297117222dc39289df13ca266c50c862705ce199437f8749110600d40e38a1909ca1ba410586010c89071e10b82df0e62150c2aa81c7118e081c395855e86db169c0cd8508847b2e640b68a211432285460e832b09fa31ec12083c90b6202c4708819113d2365c6c18e471ce207cc2708d311a8a3704632809101aa17142e583b718de015c642825f04fa110469c8a5b0a1608f213ecd831b1609846cf809f04f90cee7138a0505ce1c343a487ab1b5a206c30084de82db07cc22a8725135a2854510821b084e107421b837b058e04dc3ae81e30526089c04789e91432006419d89e513be25f44bd8875052e1bbc1b686870dd2045c17382e1110618ec37f874908de06e401a81c70f5605b4218874102d20f9c4bc424589ea36041db825f0ba234c469c844104890cee0f98a1514420dec50c801908aa1c944d68437058e04dc3ae81e305720ce400b846f13ca277c4be897b095e258c377836d06761ba410b82e70622220c34284d9038e049c2184455944210dc50a837b058e38444f48dc11b0607cc1488487194e28643ae821b143a30741278b9906560f2c06a8a4104be13846a28d3109fa31ec1e485b10716172c1db8d971b461754479801913be27947238191044e))) (q (ReplayFast.packedGroup 6 0x2c2d5409d9ce2183204ace710b35024e738859880fb01b425c4071867e2194193403f938600fa01bc3a9006d019628b8a1c80c320fc15a402986f600a202fc627031d01762078a1c80b70dbc05240138022004a02bc2e31435012601c8386807b0184510403b83d603da01cc32b068100de19083a1113e15d2019c2bb00c900c650980e7007a022a017ca19139e029a011ca1301c223d427d8854803b0e3c3a08238800f001c511401b812628f200cc3b70ba100563db83e0800f001c509400f8c9a1762004c6c103dd001e50a800f002a18d44858a21050202c400481250f961c9414989ad04461d74145859d000e0dd41bf82891222199c22d840312ce0ed410e8075013a072c01c802f00ae034c2ce86af13be279431a8725135a006449f89b5001228841128125086e1f2c39289ad011e006c3e589ad0f6e0ab41ad87770db61bec1d285a70645006e3d587490e8220641e78501064e049411180b901da031c1948265040a02642f4815b049212d436d80488033176437784bb003a14a434d82f1017a00d435584e2800f0064004800f142a0054738863512160a041458293052219ac0468c1d049e0f2c6a284e1194e34c41e485ab0716172c003801b14420a4c148866b194e0a2c2708d450162384469880231c4e391c27a8223011e227c4488dc1064228fc6cb8c650cc629044e382470b9e23cc1fd88c9120236e46d1825f1b020ce44df82db0171001e00387410012285400a800f0c6a242c00d8a21086e04dc212828b0eba02c43e58725135a023c3d587b700620c2c019808f05b602e2019c29701720c8c036856880630a2c50a800f002a18d44858a210eba1eac3db81cf0012006c21b8137084a143405882250f961c944d6808f00661c940478339022600c2019c29706461afc1f6838309220a1431b814d037227944ef803b04d5001e0048a15002a003c31a890b003604dc51084370a1a109c20e8281084a0a2c148875d0162008c11287cb0e4a26b4111808f07a6254c2b186bf09220a1431b82e113ca277c003807d069606e402e80b900da0b6c01b852f0592211c165836504ce0aca003c4270f9624f42348577000e080c118826b03b2075c13480bb006610d202bc89f012a20540a140498d26153a019c883006500ee003846880631ecc3db87cb0c6a26b42b482e705be1bec3a5834d110a0d640958404803704dc51084370a1a109c20e8225095205c200ac009011e088c00a8293068600642358075157a0dec510828b0036103200aca150012003c1498223011e0a2c00a8049034a193c1618075157a103400dc89f08de02ac06e401585160a44004875d1266003c50a8725052604dc4d6808f144210dc092849703c61f2c18b84dd079a1d0401d801b052e006400a8223068a0c443d580e5113e248200ac0150d7e15e433282e7070a1eac1618094802b0744038400f811e28740078a21003200541f484390fce201c4df889f0819005619c82b9051611bc206400f943a18d4149800f002a0dfc14482a7051626fc018889f00321032018ca1505020a4c50e801506fe0a9c007863505120a2c2708d4500120df43358ca7122226fc6e080b11c22391c7388d31004604dc092843700b6365c6c182231c4e064419c8b99002e004c1208a3f018e061c0578189147a0e6c1c94015942a003c0588e111c8e39c41408d310012008c1498137143a089421b805b1b2e360c1df84151a8a0a4420e842709c219ac00a82bd06360fa46e08e27194e0ce40478017048228fc04683931b5636b4166830114f100561df8a1d067211bc00c840d1b0628541408137001e0efc2708d4500120a4c148866b194e287431a875d002a023402d8c1d049e11cc2e583b704a6290412f8c7d18ca31bc6428023011e0ce41038259147e006436e86db08de10dc20a8427083a39c4698822500ae37040dc803103be111a02bc99b13d214843ee895313161d042bb838f0f660d6200aca1d0672285409b800f077e11bc21b84250162266c31a80151012195409785a504aa134200ac009142a04dc0078c650b520a4c148866b194e0efc140875d0b3a138421b8415084e10746a280b11c22391c7388d310c6a089402d8c7d1b2e360c04780151b8206e40ef85b1183a02341c5824f04a631bc2e58a41190a0edc12f893b07e609f200ac99b13d21dbc45c89b0801f28741bd800905822854092805b0446086c02f8057002a003c2388a6702be0344132405b850e002450a8023143a006c0588e11044a10dc149813705160a042708d3110c63704723899b138a39c46a2862709fa365c6c1875d0522016c33582bb057a27ec653891107d20fbc4ef841518ca389c00c85a9002e0f641208a3f011a0244561405b8012049421b8a150526287400d886305160ce4111808f08de26fc054837f122201d40348551037a006400b8013018e128c206805a8153287400d8863137e023c0dc8339051611bc0048a15050202c47088437026e34c46e08e471ce213f420a8c1d049e0f246328091011a31bc00c840d05260a443358ca70eba35146cb8d831c4e02a42138225024a10dc11187ab09b21d041948953092206d42c1869508d1008e09b8223004502a627087b70f72133411f408d983a0caa00dc28705160ce415c846f00120b04111808f086e0dec1138125092e2854149801b00ae) (q (ReplayFast.packedGroup 6 0x3ee07d858683df0b7c30e806083d7138411a41e989c206420f1cd831459077e38382170b6619ea0ebcd97034d0756256810508c1074e14e8e1b09950256720809483a339041c841cf9c820f1a0e5ce4109a5072671f8094838f38fc1e341bd9c3638aa0dace190b1d0276723809c835f391c2cb40ab848e02aa0d3c443015506961db80aa8343091c2e74039807227ca0cdca3913e506463c68d8c831f23a450840fb84da03ea0b5c6d902d500b60c7802c823b0474511417582ea288209bc137144105de1bd817680bf017c50d418f8aa61222089c2950225062e08381128313264c4da899081bb365c06e41878c5a212a0c1c99d0c5a022a0bdc9c50c5a058a0bcc1d506b505de1b38667051e287a0bac94f0e7e0a8a0b8c5a10111029e4f480a682db094452b416b9446108c09f841504e6139a011cd97004502c64e2873f129e22bc2df80b107e9058e0b1898482d30f7448b4165873213420b1cad51315058650e899909fd057e01c8c84825b239c3c0812c82a3160419283f6829b0cdc0ff82a0805b11ec1928c1d005903160628512828f253c71c876111da06aa09eca190a6e1a0409e414388f2123433c41378e7e16d44e0877c826b02bc4804131945e11a419b81ff12e9033e23c80ce825f0384708412d8b120852057ca59015d008e4078023158904ae44f834f0251049650c820b11c616e41d340d99332036208fc3971b15031e70d80c6823b11a43098414821736ac6d682fb0602184a07dcd4505f903e605e85f108a2389a070c39511dd008e01185c681af27144a7873f0b7e0bb448b40b18e7e253c0d5875c814f1fa42b0409f8fba2602045c9c5011502664e2896681230f94416408b8f96262a041c2a705dd01ee0498a9480eb284c5d587c5009101ae48a89130735016e12f8728805f27140d7402d809224ea011c1630b0d006e6c18a1d11ce1cbc6d58dad11c2161c17f851d03c9001e00d802d0f8e016c035805b000e287c0178023142901ae4f48332805f288c0038a1f06de016c39f801b1122284c01687c71432189c4e781a1142a1d6404788c1129e0b1c3d68051062a00bc173405b9442001c50f80b1142901064f48040805b006c0038a1f005a288c02d8634805b001c50f801b143a28543ac8a23026e01ec211806b0e7e224450989e90fba18d41b88339011e1434149843f002e1ee409884cd054e102c01680ac80d728840038a1f00d60d9c511406b944228545118137000e287c21184370a1900fe1ac88c2806f367c0628a2c80632874035830305e500b617f88a88037288c14580fb00ea270431a873f007e284c111808f1c8e288c0038a1f0eba0a041488293006e227c190802d12ce1f2c4ce837500620fe450a80b1026e253c712807b0422001400d80830f3a022c0a88075000e287c50a80b101f61cfc5118635138200b44b38375129e284c047803f04461d741408037113e18dc3e58321006204dc03d8211000a26741498e4705220fe4712801b01061e74045876b0846277c446889b0abe081c36d809113821ed4135835b125210d2048c7a909f605ec06b864f00ee04442ab883502d61fe43fa8380811706ac10b401b942a19ac653819109ea227c5cc801a81070b5416c86d5054d006e6a284e11a622eac0828a130f8a006c1e580a70716172c6e08e13137e360463283b70cc6290412f85d111e6179404e8a950126165471f89e31202365c394402d806e227c51182930522284c0478007143e28744df82bb054e00b40a3841b142a108c1638689022210ac1a8808302dd00de03a80fb138200dc31b89df13ca18d44b383750f961d7439f803f1426088c0478007143e2854058894f058e1eb402887b501161e2409480ed108609ac0a98099061100de50a8bab020a288c1488293000e287c01f8a1318ca02440538d971b060a042708d310eba01d407d873f1a8a088c3e2808f1c8e37047098191016219ac4a78e25194e00dc3d683d507161ee45cc85cb099a006c1db83f90b8e198c2e78a4111e6097c2f28729013a24044f180e080eb00fc07d8007143e2854011ca2306de284c0478137023e0cf44a782c7083601d416281a7004610f43d287ee810703e40bc403f807e047450c80411426288c1488a15090e03ec006808302fe0a0a01fca23143a0a2c07d8007143e28540588137024a253c3ae873f1432189c3d6803f0f661ed425981c30b6e1b84376839f07a2042c0c086dd074900fe39f8a190c4e1eb41ea87b303860b9c37086ed013e1b7401f409f8e7e28644e78627013e14dc37b88330dc21bb44248135007e265c281411d823a03ec0038a1f11821cfc50c8a13011e273c3138a230eba28543e5899d0dd216140e1894f058e1eb444f8182823b001c50f811d1182277c4f28a1d01f628540588125129e042a092c007143e288c21186890526284c19c808f08de0aec153802d0856044420d835101f202e4090c2d705a60bda085c75d0e7e286431387ad07aa1ecc0e186e1021600fc49486b0823b288c09b8a14823717c405e83951c4902ee70c80ba8227351427085ca81f7001c50f8a2101622852070ce3f152a165404940dd898636dc14d40d39b6a1322068c58d1c79032e49385e6818f249c71840bd9192179a05dc8c91c6102be6d28dba8157368c2e940a99b4636ea005c00b0b61029e1e485aa814b) (ReplayFast.packedGroup 6 0x8640058001143a1f2c4ce879d05ce2adc3a484f109ee025c042820b0f3e0d52007ca23000a009c50a800f142623ec18c400f94462854002800b143a287c50988fb04ba009c31389c50f96150409e82e7005600140058a1d0f96287c50a8a210c7a1c94511837b027e0cfc00780970eba01c2015c0330eba00ac3a44033943a26b427884f7010a193425d402b801628744d68a13142a288431e8725144600141bd802704ba04fc04d81fd00b225544a480430dfe03fc01a8885110602d42aa826b0e5603b4225841080172884511800504ba009c3138a15027e026c0fe805906720ae4005821906d21d744e28a8f123604f455b400b943e002c5118a15004e001450988fb0631002e19c80050572288c48d8a151442026c12e813f03fa009c0158a130eba23ec086837b0c4e15044e282dd027a2adc1398a990a1a0a44149841d1556096c10f820d028604c43f7832f0a1e127401a806d11ae1b32002c005004e28540fe809b1426288c09f83190ad614540cf864e800b001450e899d1b0209740138627142a288431e84e11a62389c511813f03fe026c0fe80591a8a13f461689c50082284c0c187cb09ea37044f289df0f3a0b9c0058a1d03061b2c0bf86c90f96267404d85410e4a03642cf84f7019a0a74271400b943e384c10c83950eba1d2455b8bab09e2227c44684ad03aa025c16f82270c4a2e6429785c509d2013c2e580e51b2e064c03b862104de01cc63d807b0ee22404155805a800b002c50a8a210c7a09740138627138a00cc09e82e7144600ac5098339027e07f404d842304320d9c3ae850d0e922adc14984fb09e213dc44f846f042e1f9c15380050452044408582dd030e082c466853d09720854387410b88920d4415883bb0486079c14c400b9446285431e84e11a8a34c40ff8c2d04ba13f40198c7b001604fc0138a1f0446284c2a986250b8a172c31389c5027a005c51d8a051c22026c0fe8059021637047138c650e020aac0eb8a5b0a16307420c410b8c4e288c14488630506287a019ca23142a284c0fe80330ad6193a013ca23142a04fc01381008133271409e84e6804f285412e8a23013605542b981a3027e07f402c8a8f004d01164418412804f32a450a8a23013605540228c6507be03545208027143a28841b3863d1b0230742708d451a62097427e8c7b00160e2c2e58e271b2e12bc0b584f51b822e6403a829a808b009c60e8a150c7a32a40ff825d1446026c0aa85730346389c09f81fd00b20112038c04305c901167088a1f143a26746c084e11a8a34c461684fd18f6002c1c585cb1b2e12bc54780990f9613d413783751172154c111841901aa290412f80451b8206b40f087850ef60d22022c27b04d9009e511809b142a15cc0d1815504ba04fc0fe8059151e1d7450a8a2301361e84509821f027e07e42b981a302aa07fc12e89c5027a365c19c8a210c7a13846a28ca91a6213f463d800b0716172c71380450846053410c836702d614340858ab71b8231942378bab07be12b406a8701148224ec3c281ad1b060b540134045942a18f4511809b0ae6068c0aa81ff04ba271409e82e71b2e0ce460e8c7b1952389c09f81fd00b213f46168a1f1c2231941ef80d51482011416e899b05ce09744e28a23142a04fc0fe809b0fba224418a84e7063605ec17c81b304e601c443983751172085c212878f09ca085420440459b8204d46c187cb01320dd402282d505b6009c212818f0dfd04d66988d45138e1384654800b0716172c12f80ab04a21dec130893b0f0a04d412381ac84a3144c128429d806a0b7c2aa429b92760a563c281ad89c209bc12f872903590a3e5118280850b253c39f8085102e13c419a400f868e2874392899d14d61994293800e84bb2864511809b05220a4c3ba8a1503fa04fc28a8a1282531cfc4e0894f04aa0d74094400f8eb6003c2cf40c58e5203140f142498ece028a0ebc9c70f0a365c11a81e303ae092210ac06d031d04b610a8d9f025906ce39881b2825b04b412e428394322714547813d02d509762eb823c83c30784128c80504a1052e49d825d009103fe07f814a806f360420087851b02287439480a9006e07820cec17b033a118c263427d81ce03940d84073943228ec039841282a330b413e815082bf2eac60e815e84fb15f412e427b8086139a136ca1d0a8a1f5c43d8725085d099e4d6887b0e4a10ea0b6c53502da14ba051c77b0146170a085c36706ee101c085841e84cb13845164261849e15b4632870084a31ca4124c90100f723cc03d424791c228120ffc1ff142505ee3ee817a83ff001c1ed8a14830f27140c34135938e00ec3c284e103ae23cc516813500f502563e0809480f7278c05e807a8397351456381fe835b2404516824680f7071c0e4807a812b06f42f88095039606b211fcc6518fa1c046a28a1703ba1e1411f412f8f8217c404e812f0359091e6cf88e7097e08f2122c1c7012508fe2708a2c847b1f042f8809d152a04be04981c7039e04bc3bf41cb8126072c71d812f01a108e64f181c6825f04bc70940a587be0292113c3e50149088e2a983e483ab07541f2421b87fa14ca0f1c729015e13d40f14215832202bc6cf8896840b224c49742019122168a0ffc4e1034107ae6a28a3503d506560d2826f080236ac6d688e1032a06620f9c41310be170a08fcd45023d)))) (q (q (ReplayFast.packedGroup 6 0xd2c1a98339000a286c24b8635024604740a781cd040603a408b81d90aae01b405b403b83ca07a200ec3eb023d003e30280051436003c50c86e90c4e1d644488a23003a070c39f838e803b001450d801d007611dc4f4403b803a284c510837b11221d64007800514360c6450c8a150dd2189c50e83390076108c4e2813d09ce0b9c1398a9911be177c0fb8323028204ec35e82910382000c152886501c6007a01dca1d0672023c0028a1b143e07d401d8005143628644eb89e8807722443ac800514360c6450c8a150dd2189c2ee85db00b21f7c1d5853d09ce0b9c03e8955129217b41c780b90862137c40c80ed11d50076509808f14420dec007800514360c6450c8a150dd2189c55185650ace21b443380590382017c02b86dd007625544a4801d061e0a44135844d00e2287c21188df0d3a019c236801f118a05b438c865302490076509808f143a001450d800f14322854313856500b207044d383391546017c37480570dba00ec4338a2106f61d6418c801d084611fc13889c511be04f40fb814102760a4417380e3054900760028a1b143e003c50c8a13142a287400b886d0ace1594551808f14420dec37486270382269c00e83830d7500760028a1b0aca2a8c00e401f943e112423f801e80e31d643928267121a0b9c4d7874280b322443ac8a190dd2189c3578737071e12cc1d385ed0bd60d5a01dc5670aca2a8c44887590632286431384e7060e04f429b8681137225941ad8726803f005c283400f9446284c002800f003e1d644488a1b143a01ea00fc6051b2e001450d8007185a28840078a1d003e287c50a8c6507be13846a283951c4e384c3e384f510f636043e28ca7133a2e6460e808d175613a4064879d0cc600b42e58a41039603dc394828d0bca0a0469880351b3e203c4f181c7035e2a541e18e3b0efe034c2c381e50492020200fc01f0c09008e6168ca7183a020200fc0051436003c2a2801f0d5e0b7200fc0051436003c50e87c7135a0a5c0fa8023003e279c02c86db00ae18d200fc005001e286c50e87c710f605f42b389ad052e15140fa86350d7622d44de8058803b286c31a88b503761f741f1856711221d6450f82dd1336193435d88d5031226f42d2835b0a3e0e3c13487410d19003e6cb800514360a2c3ac8891003a17742ed800f0ebe1cfc2f5838f13d21f7c50d8073057218d40f6869713821b6c50f866d013600a2007c005143627a40028a1b000e28841bd82811a620a2c6a28ca7185a0ae463283df0bba176c5cc85530cc629044e38c1d08321f7c50a801709c202941c585cb0c6a125c713808f0582008c3e280010d5e22ac00783ab0cbe360c51d89a704be0ff429980ab0f0a28b40f18d9f0076028411685c70422203c056801f097e079450286c10bca161c22c80d31c2201c200ec023000a286c00e800d07c627a200ec005143627a40028a1b004618d402b828b142a023c10389a70672096400e40ad81022eaa01dca2111221d6427382e704e60e3c32787410b25007650d8a210c6a09e42b2861500ae1b7436d81f106f6125c44887590002235400e847f084611b40d8864d00761aea00eca1f096e266c32686bb0b4a049c28f8189137a09a41ad801c807716940c4868d137a0d6c07e400185ba000450f40238516001450d80230dc61cfc3af85f70eb222441c7803b0de2026e39f8891129e286c4f481ed0fba02b41cf86dd02f100ee01d80051436008c3ac8891143a01ee4f4800d0bc100ee0028a1b0dc61bc4011894f0ebe17dc3ac88910e7e0e3c3d987b5007622bc0fa83a300f5008e01186048077287c23f82b90051008e6cb803b000a008c50d89e9143611dc2b3830d04ce0b74351800f0b5e17e427340238046001450d89e880770c6c0598e13143e288404d8e2714420e540028a1b000e30b43748445194e2eac25680911482044c27a8d8104de351463e8c650e021f145cc857d04ee00ec394828d0bca13a450a82811a6202646cf880f13c6071c0d78a95078638ec3bf80d30b0e079460e81508167287415c8a1d1442026e50f847f0051016639287c70eb2224424289bb06b6061441f8061129224fc119844f156d008e0028a1b000e288450a8a1d0582360c6cb84e1185a1ba42228ca7175612b40488a410226351424b8e2718fa2ab43e282b9011e18d46328b99002e1c0427481dd007606941408d310f0a09940f18d9f0046001450d8a1d0582193c11482dd1155008e29c89a7183a28fc0a881e50046161c25f85e50d82193c22c835f1c220e6c4f180d300b1026663e8d450e0207743c28264812f286c31381c080f707ec3df407393ce0812038c7c100b1016e0de805a809f06bc0274059838e1dfc0d7805880b7071c0e880599c76013e1e18a94808b02744f18245152900d6544802d0f0a0992015ca1f016602d417582e901e20eb2013ca1d008a028a005c62d151e002a007c87b0fba22ac0be400b8c5a0262002ca230516288c50a813f129a284c12e800b0cfe00142df81fd0136273c131862709820a4c079400b84ba00144e1862d1426288c50a813f129a253c2df809b03fa016439f875d052606ac07983af10160d8c115864503861ccc33e871301ae0bb4446889b1046248c1e88417114626244ef8100800b288c50a8027000a002c50988fb0631002e5118a15000a003c04d82930eba) (q (ReplayFast.packedGroup 6 0x241438a15002a108c00d80bf133a1f2c25789c50dd2189c007808f14ce0ce402f875d113e0d4c1a583190dea2adc10982e709e209cc4aa894909b2177c09381bb049610c4077844b0039007e6cb84f509c2351461680010aa6089c6538d310716172c6c0826f14362e642a080e1133a0f9463286631482097c3948901097e007c3b3867f0b4e2eac2e48c1d006a02042508d9f03ca389c013401f98ca36045cc80e11a621f2c25784f5138a365c6a28ca70066389c2f2801f183a2eac01a80811b3e0794017402791ce161c2f28026805f239c2c380278f82120402d401f8ef6170c051871100f2221444d8026803b220c11740158036000400480051436001c50f8541002a389c250800d02fd00560028a1b000e287c5cc8c2d003630740078dc11c2213d42708553194e0a0400e8d810f8a007c20c8d971a8a089c698838b0b9609bc47983e50ece1e0c0cd8bab0bca29040b9825f0029007e0028009143e2e6400d8c1d001e37047088d9709ea13846a28553044e329c1408d310716172c00e8d8104de23cc1f284fd0f8a007c520825f0e5224044f180f9005e001450d8007143e30b460e84190aa6329c311803718ca086a01bce11003613d40078dc11b2e00746c084e1050234c46a28785145a367c473877f000a286c0038a1f173230b460e84190aa6089c653838b0b9609bc47983e50f8a188c0cd8a41006e24044f180f9039e013c06884810b0e07946328081175500be0e3804f1c761dfc4738d9f145a1e1449d8c6500e900563c28729145a240400a401f80722eaa00ec4e11a8a001450d8007185a003c2a98227194e285400d8065050234c41c585cb0012287c708899d095e13d41f284fd1b2e3704058801700be30747138a3b140a31ec18c80d5083229043b889c7127606843c288f3046a03142f2890113c6071c0278e3b0efe239c6cf819103ca1604632850a8037285400780010012001450d8007143a299c44f801b003a287423f842306de003c533889f011e0a443ae82b9067227140028a1b0dd2189c01483190dee19541738ab7071e09cc54c84f90e820c8c34e800300d20bbc00f82b9073a004c1eb80c308be14aa00eca21007a16fc4a7873f09421f84017401b801e2874533889f0eba0a046c18a15000a286c0038c2d0aa60f9400489c50dd2189c27e8ca7143e3844143899b002e307420c805f18f60c6437b80d505ce2814520838f04be1cc432a8e27001e37046c184e11a8a00141138ca71a620e2c2e58d97034a23cc2f285c30ee224ec3c2801d018a367c48089e3038e013c71d877f18ca006a02fc37b001e299c1a58353011e0a4408682b90672001450d862705821b0434e864f02860e1408e8203041e03a42d680b702ce05740368133046100564f181c71b3e15bc02740098012288439f80051436001c4a7805f133a270400a85b50ed6054c46d81b70a9213dc17681810b9100560028a1b000e30b40048a211756017c0078a19002a015c60e8a891b2e13d42708d45020a329c25684730b96360413787cb133a1e7450a80911482389463e87c51b8200cc70988f31732057c0ee80f70e5224044f1811b18ca35140028a1b000e30b46538151023e367c473877f039e013c71d80d1078a222c240877b13e203ea02bc00f1442253c39f89c1142a108c3e5836f0582193c038847f00ce04440d483b08013003c50a82811a62005450c84970012360402f84f51b2e37040028a1b000e30b4653855300ae239c6cf823f183a106202bc00f1b82365c02f84f5142a0a0450c8015092e00246c08005194e286c00385530122290412f8729120213846a284451a620e2c2e5826f18ca0e5463e87c500ae003c6cb805f09ea286400a8497001236042708d45000a286c0038c2d088a329c50a82811a620e2c2e5826f18ca0e5463e87c51b822e642a980911482097c3948901097e032c0398bab183a05440f285870902031c0e381af152a0f0c71d803302061d9c0e94073802a0e540078dc11b2e017c27a8a150502286424b80091b0200146538a1b000e2e642a980911482097c394890109c235142228d310716172c13784bf0196319463e87c51c4e1f040e381af152a0f0c71d81bd0902161c0f28c1d02a22eaa02bce1311e602f405d81c7009e38ec0da84810b0e07945d58c1d17320542019c73f129e26743e5879d05ce18bc0d5875c80130dbc004401580be019450f8a1500be26b402b8d811c2213d43e28d97000a286c3e58297050200540028a1b000e2e642a98c7d185a329c60e841903ba057a00ac0731c4e0e644a788af076600cc00a875d0e9101ce698800f1b8213846a28241000a329c50d80070aa611cc2e5826f11e630b40488a4118fa03dc394890113c603e43c28a2d1b3e239c3bf81cf035e2a541e18e3b01a2188c502848113e2161c0f28581183a1064632850a80e3288439f80051436253c1cc800f14ce1d7444f89c1026e0954157812a80cb288439f894f143e1c9400787cb13820ecc457854700ce01943ae81aa80cf299c3ae812a80bf28640078a1d0582299c15c864f0eba1b0444f82290712017c23f865b00520e0c510894f0e7e04a450a81750352108c4ee405f801e287450c82c10c9e08a4533889f0eba287c4cd8a1500ae288409b812880af003c50c82c1011e193c09d810d05720e2436080cf14ce) (ReplayFast.packedGroup 6 0x41c6e0800100ea00cc1928a3b1276006c3c28d83046a078c257890118fa175c11e8021001d00ce2708003185a2e641118005194e154c0c586631482351469889c7005a001c6e0800102e602043c281eb03ca0644096400f8076003a018ca23143e0d9c3f180870846001450d8a1113820bb41bc83610c960bdc14980830c9d00be0478a1f067206e4327821313b9001e50a8007144500b60d080ab09ea1082015c0071b8100a650f873f1382253c0028a1b007a22fc04485bb06ce05a2013ca110fce0d7423782548047384c50f8a211c4e0e542f2823900150086001815114210056142805c8003288c0008a1080170054005809c803f007c508401d943e108c13e80b8802b005454a4005800a284200ac0930017002c511400f9b2e13d4515400b851628440008a16800f001c0148a1a8013288450f8367011e0ce400e400793d22844019828b000e284c3e2828109c23514698831f061e0c6c3ae8c2d1b2e11bc3ee838d1732288471385530446285c6328029001e18d41448663194e062c52089c70016005463e8023004215942b38009175613a40a487370afa00b450f8e1310720e3c3c28395037e1edc11a81a711a216040f281e91b3e02a444b828d13c602f40e48a95038e024a004c28b1a8a0a0469880331732154c61682230cc629044e3818b1422003c7138a2114261f14270831f061e15942b388ab175613a40a48229005a287c709864f0f0a0e5411a81a7003a28746c084f501321ca400440239422285c0078635051200a400387dd061e0c6c237838d144227a4509831f0552095c4c58163143a04e450f801708c6108c263827d00261b7c3278a730a21002e31a89e914321ba404f89c5001621a418e8027055217b446a4021937a26d463e8b990446198c6538a4103161f744f484e11a8a34c42f0817d0a2228746c1887910fe081c36d8c1d04be104c1ac89a7083206942bb8099175613c46cf80af03b6171c40780dd04fe12fc04a401d943e108c510822508c61a24034801301e203a4075827d05620d44241815b0faa28bc02983d2802b003c31a82890fba11bc1c68a2113d2284c37489c5008205ec0c982a9143a287c018819d134e025c352865e800f001c31a8a16800f001c509807705160c7c18a8a110ebe13ec02680df01ce039450b828b0e7e253c3ae830f14220c6c23787ad0f621d7c2788201000a003c189802f0a7e28744e089e90fba20ac0e2801d107619b4108823b1151001e003821d021e04242b28e27144200cc6168bab095a089c0828a1114261f14140828b09c23514698831f061e0a4418d82930eba11bc29e8c7d04a617146cb8a1718ca00a44f485e10a22172c0078ca7173228746c18207183a29042748017134e065401a825f02a2367c05781e5112e161c25f8015143e108c1b5401582c604bc40e8dad01a5001e0038a170c69001e18f8315000e088437186e90de2013450b875d05160c3c508831b08de284c03b8315103e03b401b84fb0aee288450c822501ca0c7c01082910526003c14489e90fba0f4401f898b07e208dc0fa86dd10fe20744178329143e146c1c780510f46108c3b980150a1a011c1eb84ed00d208441a8805502ae05640154007861e0a2c508831b144211bc7138a130f8a2eac140875d006630b402189e905160a04019875d061e284418d8a2108de1abc39b838f0f621edc5d58c2d183a17742c58d971c4e12b411381d514261f142708d451a620c7c18a8b99007217142e58a1718ca00a40078177014e234402c8049194e287c70982ab000e108c1ca88df138e1e142ef824d046a01442f181a701b6310407380230b8e079439481e90011010e4f48a1718ca00a40078ca70c2a07c40378b99183a287c27483951a8a34c42568c2d03aa198c52089c70316003c6cb84e1005a1e1411a81a7008605440408c7d187e310429b8a9f0366257a021c06f1c26365c0f281e91b3e02a444b828d13c602f40e48a95038e024a01bc8790f6608bc40d838e8067000c50b402f8e7e15743ee807f0c8e1924337400d801a00bc42d8412805f00340f94029942e00145084027828a0ffa00fca15143e108c08a816f00960d4200eca15143e04541ba8463084628841a888bd117e012c46a858b02dd000e0018a108037351469885cb05290056488869d0085003642b88590b8500261468d9f0bca203c0224007983a052a001c005000e286a000ca13000a286c00380090dd2189c3e28d9709c235140078dc1185a329c4e280010aa60f941138a15003613d42578015050234c41c585cb003a384c0018d8104de23cc00680a101821d9c3b081df1756307429e8a890336290412f8729120202f400f8e2713c631940e38b99009e00d44f6400d803a384c00d80051436001c0008a15002a0a0400489c5095e000c013899d0f96286c3748627129e00340bf84a10d5e0afc07a8a7f0cb22992013c00f1b82365c27a84e11a8a00142a98227194e34c41c585cb1b0209bc47983e51442389c1ca85e518ca198c520825f0e5224044f181c7009e38ec3bf88e71b3e28b43c28b9909fa0014653893b183a01d200fc1710941000e21180bf0f96003c04780051436299c19c82b908fe1d7444f8003063200a402b40038c7e1bd4510800304e100760028a1b000e003c50a80150502006c00487c51b82007c0028a1b000e))) (q (ReplayFast.packedGroup 5 0x2eac255400b818202840028a1b0c6a2714374853d03bd002600580090eba001450d8635000e287426a88f10b6a2674006833313be27940078a1d000a286c001852700ba20fc42186190d4d003e0028a1b0c6a001c50e84d513820de4001894f0d5e0bb430884f70b7a15dc44487b304d610d2004c0070016003c0028a1b143a267400686350022001c0058005143628740048332802314bc29384d5117e0bb42cf85bc8013001450d89df13ca253c31a84d505be07bc48284f10011003e50e899d0f3a0b9a006c90912060ee2005c007143a26740028a1b0c6a00ac6538003185a2884712837900220ccc4f289df00160a0435786c5183a34c429386fd049e14bc006856d044e09d41c58a410026001c6c08a1d09c213d40074013800630b460e824f000a286c50e833313ca277c4ce85270a5e00342b68ca717562a2429e8198801f365c00d400b800a286c5108007143a18d426a800b144222fc0028a1b000e2874008833313be2794001894f133a18d42cf85270a5e1cfc41f8843001e28840028a1b000616d43088429073d003e042801503de13c400786fc801728844578a1f117e001c50e801106f2253c712899d00561cfc3ce81ab028e002c0018a21129e001450d86e90b7e12840c6824b032e0212005c281000a329c0018bab095a02445208007143a13d411388af1c2636042708d451a620e2c2e5825f003223cc2f2800b038e278c4808d970e51004600387cb1439003e35b82b68013001450d80030c161ad43074007944628540108a1f084628440038339142600244a7873f138200a4013800f028204ec15389bf0eba11bc327812b04aa08742da820b00620cc2007ca13144628540108a1f0846001c508894d001e00441b38415052610b40094011801e288c50880070672284c0048021142a287c2118029004e270439f894f0eba0a4c32782a7043a26fc237812b04aa16d4198400f8012270439f894f142a30745118021143e108c088837306a2007c147841511420ef40d4806318ca003a004c007142a284c00b8a11011e288c0108a1f08460ce451083670022288c0108a1f14420d9c50a84230892389c5088a13183a001450d813b0502193c004831900c631940074011929a1054149842d0866004c0088025005e048405c4013943e0d9c047868906720a9c10489bf00d2004c08c8483003900860168021142500b65118e27050228445098d970f8a2eac6328c1d006601ac0074021800e00040028a1b1422023c19c894f07d2059450987e709ee2154193400f89c228440038a131b2e2e641118005194e154c0c586631482351469889c7005a285400b87c51756) (q (ReplayFast.packedGroup 3 0x30740b98d970035003616f83c10a5e0cfc03684e90172039451d819b1482365c00d8c650435002e0038a1d000a286c31a899d0016022c0048e270026307400a400b800e36040028ca7001a290412f8a1b0012389c69889e513be005c3ae80071b0213846a28005194e000c2a982270716172c50e84f50032286c06080a1133a1e7401589c50dd21c1c2d9800b001e24042eb802301b2177427b824b0aee065c30b8061002210d200bc013183a00560018c2d0831004e0038d8109c200146538d310ece154c113838b143a13d40068a41005606646cb801a8023220c0b0400f9b2e1ca2006c003185a1d9c2a983e50336) (ReplayFast.packedGroup 2 0x142e0004511828a8003288c5098a150002001c50e87cb0502002c0038a1d133a1e745088005011e13d40048e271a6200ac6c08ca709c2000c61685531732089c1f2838b001a13840028ca71a62000c616822707160f945cc8a11000e00ac3e28d810ef62eac274819b1482))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000080a000000090005000000004000000084008000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000080a000000090005000000004000000084008000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000080a000000090005000000004000000084008000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 75, 86, 91, 122, 156, 158, 172, 175, 205, 207, 215, 234, 243] 0x804000080a000000090005000000004000000084008000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
