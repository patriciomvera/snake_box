import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21c434867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11518d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x124818)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d42a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb7d68236)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13e2744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee5d53a8)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2ec4f89b)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2744a893) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc7d8830e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2744681d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xfcdf23e2)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x20238440861)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdd5b324a)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x128649276))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc0d7a2f2)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12d82a)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1b235c6a8d3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe75c738c)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x116a2b)) (.fork (leaf 0x15a2444688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x122814)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be27c4d81f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x102dfe260)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x104169) (leaf 0x133836))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744c821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12589a)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023f47c881)) (.fork (leaf 0x17627c4d893) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf25dd256)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac5d8ab)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x128820)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcbd9031e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xffdf825e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x10616d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2b452825) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x143856))) (.fork (.fork (leaf 0x104151) (leaf 0xdfdb836e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc4581300)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x6604c)) (.fork (leaf 0x1422744681d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12e8ac)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x138840))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x11a804)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xeadce252)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x123816)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105603262)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844f891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x141852))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf05d9256)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021c437851) (leaf 0x114621440))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3945a8a5)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x114a27)) (.fork (leaf 0x1aa2744c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe3dc024e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x110a1f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc9d8c240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfedf625e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e234466891)) (.fork (leaf 0xe21b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdedb624c)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3746d85b)) (.fork (leaf 0x102a03) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc2d7e23c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x5602c)) (.fork (leaf 0x1422744a88d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf85e925a)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb1d5c2b6)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1298a2)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd1d9c244)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x103e00260)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c629451883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3b47586b)) (.fork (leaf 0x11218f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b124a)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23646b899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645274))) (.fork (.fork (leaf 0x109145) (leaf 0x11d88a)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c460881)) (.fork (leaf 0x10f19b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf45e1258)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba354668c5)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe65c5388)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xcdd94242)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2844f88f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1308b0)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220430841) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc658523e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x79072)) (.fork (leaf 0x13a2544681d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfbdf025c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb5d64234)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c889) (leaf 0x14785e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xecdd2254)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd55a3246)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106e06262)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21a433829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd7da8248)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8d6a236)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148860))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12b826)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0xfe1bc2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17a2d4568a5)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1aa25449815) (leaf 0x144858))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe35bf24e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x18628c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x120810)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f8ae)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12681c)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11e80c)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x4e01c)) (.fork (leaf 0x13a26c4681d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf75e725a)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0x1378be))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb0d5a2b2)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe7dc838e)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023846f8d1)) (.fork (leaf 0x15a2744688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd0d9a244)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x1be27c4781f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1035ff260)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xde19c27847)) (.fork (leaf 0x14e29451883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x10d18f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb024a)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x125643484))) (.fork (.fork (leaf 0x103145) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023e478881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c8a8)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc31853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2644b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe5dc4250)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x121892)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x19222424809)) (.fork (leaf 0x14227c4d88f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1a625449883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe05b9370)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043f841) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f80e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x6a054)) (.fork (leaf 0x17a2844e81d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef25c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c63897)) (.fork (leaf 0xf21d439855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb4d62234)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x112a23)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12a824)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744680d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd45a1246)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04406)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3746684d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844f821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf15db256)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c436851) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1622bc568ab)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe45c124e)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xcad8e240)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x18620c21803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f725e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a233448851)) (.fork (leaf 0x1da1b42682d) (leaf 0x110619268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a228448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdf5b736c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f43685d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f2fc)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x17a2844e88d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf95eb25a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe9dcc252)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd259d338)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150870))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x131832)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c62cc51883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb224a)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13b846))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbfd782ee)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x5)) (.fork (leaf 0x1422744d895) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf55e3258)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61cc31833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8c5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe6dc638a)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1101df)) (.fork (leaf 0x19623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xced96242)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xda1341680d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd260)) (leaf 0x1111c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1111a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3946686d)) (.fork (leaf 0x13a2644a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12789e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc758723e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfc5f13e0)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc2a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6d66234)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xeddd4254)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e18d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd5da4346)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1328b4)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844f899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x124898)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21dc39867) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb8569236)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x17627c4e89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xeedd63aa)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f636c5d89b)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc8589310)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x10915f) (leaf 0x12f82e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43582d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdd5b3364)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc3585b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc157b2f4)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x87)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12d8aa)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe7dc8250)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x122894)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x102dfe3fa)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a169) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x20230440841)) (.fork (leaf 0x14227448821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239464869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b859)) (.fork (leaf 0x106a0b) (leaf 0x125643274))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbd5732e4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f478881)) (.fork (leaf 0x17627c4d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12c828)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea35469855)) (.fork (leaf 0xee1d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1722dc5a8b3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4688b1)) (.fork (leaf 0x13e2644b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1288a0)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x121812)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x15222414809)) (.fork (leaf 0x14227c4d897) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625449883) (leaf 0x144681286))) (.fork (.fork (leaf 0x109151) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x6704e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfadee25c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10813f) (leaf 0xb4561234)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744680d) (leaf 0x140850))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x123896)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04262)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21a433829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c48821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba56d236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762744d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf0dda256)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c436869) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2dc578a7)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe3dc037e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xca58d240)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d638c6586b)) (.fork (leaf 0x16228448889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdf5b724c)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f63746d85b)) (.fork (leaf 0x104a07) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5702e)) (.fork (leaf 0x1422744a81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf8dea25a)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb255d2b8)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422644b889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe95cb252)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2744888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd1d9c336)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x103e003fe)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xba16c2a853)) (.fork (leaf 0x1c629c51883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63b47586b)) (.fork (leaf 0x11318f) (leaf 0x142854))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdc5b1360)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10c145) (leaf 0xbf57723a)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x20238460881)) (.fork (leaf 0x11419b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf4de2258)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1cc29833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da394668c5)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1458da))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x13623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xce595242)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2844f81f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be35c4f897)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12781e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc6d8623e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744a81d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xfbdf03de)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb6565234)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xed5d3254)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd5da4246)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f89d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x107607262)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1dc39867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb956b236)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d81b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12b8a6)) (leaf 0x1141bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10f1d3)) (.fork (leaf 0x108a0f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da394568a5)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1121ef)) (.fork (leaf 0x16a2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe35bf37c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10ea1b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x120890)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11620c05803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfe5f525e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c234466851)) (.fork (leaf 0x1da1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12689c)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11e88c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x17a2744d81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf7de825a)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb155b2b4)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x129822)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2744688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd159b244)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1035ff3fc)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x16629451883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63bc768eb)) (.fork (leaf 0x11018f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdbdb035e)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a869) (leaf 0x125e44274))) (.fork (.fork (leaf 0x105145) (leaf 0x11d80a)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e460881)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf3de0258)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63cc5d8b3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5250)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba14426845) (leaf 0xcd593242)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2844f89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130830)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13625c49883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2022043e861) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11f88e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x73066)) (.fork (leaf 0x17a2744a88d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfb5ef3dc)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5563234)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12a8a4)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd4da2246)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x106605262)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3344684d)) (.fork (leaf 0x102169) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1722d41c835)) (.fork (leaf 0x1c22844f821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbc5712e0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x1762744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf1ddc256)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c434851) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17a2ec568ab)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4748d1)) (.fork (leaf 0x1aa2744a815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe45c1380)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcb58f240)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x12222408809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f73ec)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x110619430))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xdfdb824c)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5d03a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12e82c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xb355f2bc)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xea5cd252)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd2d9e33a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x1318b2)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf61cc2d853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdcdb2362)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc05792f0)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x85)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf5de4258)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61ec39863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac668cb)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe75c7250)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1141df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xcf597242)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e26c4781f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x10a163) (leaf 0x1025fd3f8)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x14227c4e89b)) (.fork (leaf 0x1171a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2644a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe25bd24e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x18622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc758730c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744681d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf225c)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11b806)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13e2744d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee5d5254)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd65a5348)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4e821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x108e0a264)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7e44583de87cf0e641bf83e586820d0c12843c18782219c1efc88f04c50f764d589190d550f26244848b0e6d0f1e4b5896308dd0f0e418883504ad0f064da8863034a219a19cc339066a09421dfc33f067a09421dec315063609821ddce2f1c7d0ace1598c8a87730acc64443b58566321a1d8c2b319090e9e1598c82851b0a345cf43a3851a2e721d0c28d17350e6e1468b9887270a345cb416382c62e421c4c163171d0dd60b18b8c86e7058c5c5436982c62e22154c2a916e50d8e1548b7086bf0aa45b7435d85522db21adc2a916d50d4e0058b62869f0b44585434d85a22c221a5c2d1160d0c4e1688b0485ff0abc57442b5856a2b6217ac2b515ad0af615e8aca85bb0af456442ab95760b741558aac85e70b7455442f193461f62177c9a30c750bb64cf84fa85272674149414b933a052a036c9a100d90b9e1c8837e85c310d44db42d78d6a18a434842c78c0e18244e2406580ca018c2f4879f13550ace63f800119010ac639f87410e861d141318825105227120d3c1a713550ab64d48691145a1a3a154cb6704d62da20b1cb85170e05860b08639135a058c4db4161935605844db428f96ea27f45bb428d972609dc5ca428396a62d444fb8b268017002c5a68b3a80170b8414782d1161a0b3c57f82c715de0ad456f82b3051a0aa415682b10506002c71e8e3b14dd002e0058a7c85070a0c54542b185622a52156c2ad15450aa61548ab2851b0a3456142b385662b42147c2d1059e0abc15a82bd16422c8c5888b0b15f62bf45798aeb15b22b2c16b82ab051e2aac5568aa71536032454c42d795762adc16b42e185a20b3c1578b3716722c9c16f8b1d16162bf45748ae113ce2b8a16fcb27161e27c458842dd85ba2a5c1328a9885bb0a3c54d42d78bba269a168cb0104da2c0a167c2af058e2bb2157c2cf05a20abc155828f157a2afc55b8aab155a2a9c54d80c715310b4615e8acc859f0ad456d42c7858e0af41598ace858f0ad456e42bd958a000c56342b595a609a456a42b3851a0abc560428d85520a3455842a9855a0aa455042ad85620ab454942b185620acc71d8e3914d90ace0058a7a85630a0c54442af851a0aac557428d85520a3454f42a9855a0aa454842ad855a0abc71c8e3714d50abe0058a78855b0a0c54342ab851a0a3c54e428d85520a3454742a985520aac71b8e3514d10aae0058a7685530a0c542428f851a2a3414782a91c6638c453242a9801629ca147c28315010a36146828f1c6a38cc533428f801629d2146ca830507268453f400b933a29c2004c0091456002a140c0091452002a13fc009144e002a13ec009144a002a13dc0091442002a003c0091426002a002c00513aa001a13bc00513a6001a136c00513a2001a001c005139e001a000c001139a000a135c0011396000a134c0011392000a132c001138e000a131c9a3133e2702130c9a1133a26fa12bc99f134626f2128c99d134226ea11ec00b1336002211dc00b1332002211cc00b132e002211bc00b132a002211ac00b13260022114c00b13220022113c00b131e002210fc98b001508764c4800a842b25dc005421392a6002a107c951001507ee4a7800a83eb252c00541cd91d2002a0e4c8e70015070e3f9800683671fc400341b18fde001a0d5c7ed000d06963f5800683471f9c00341a18fca001a0cec7e3000d065e3f0800683271eec001418d8f72000a0c5c7b7000506263da8002830b1ecc00141838f5e000a0bbc7ab001505b63d4800a82d71e9c00541698f46002a0b3c653000d05963288006827b193c003413b8c9a001a09cc64b000d04de3248006826b191c003412d8c8a001a091c643000d04863208006823f1874001411d8c36000a08dc6190005046630b8002822f185400141158af6001a089c579000d04462bb8006821f15d4003410d8ae6001a085c571000d04262b68006820f15ac00341058ad2001a081c5390005040629a800281ff14cc00140fd8a5e001a07dc52d000d03e6295800681ef14a400340e78a4e001a071c525000d0386291800681bf148400340d58a3e001a069c51d000d032e26e80028193136400140c789ae000a062c00709aa0012060c00709a6001205fc00709a2001205ec007099e001205dc007099a001205cc0070996001205bc003098a000205ac00309860002059c00309820002058c003097e0002055c003097a0002054c00309760002053c009096e002a052c009096a002a051c4950011025e2278008812b112c0044091856a0012047c2b300090236158800481170abc0024089855a0012043c2ab00090216154800481070a0c00040818502000203fc27d000101f613d800080f705b4002407982d6001203bc169000901d60b3800480e705940024069827a0002033c13b0001018609b800080bf04d4000405b8182001202cc0bd0009015605d800480a702e40024051816e0012025c0b5000901160598004807f02c4002403d8116000201dc089000100d603f8004806701f4002403180f60012017c077000900b603a8004805701cc002402980620002013c02d000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x153a259c9a9126e18c4348446f84d6131a22fc26908bd0b5e16b89a887df0fbc4dc44398d86071c5a98b510c0a168c0944009887200241d984a1096511ae4dc846f143e11aa262c4c5134d030e13680c28c731aac4d546238d6226aa30fc46f1371119e23389b888e311c44dc43f187e226da30ec7391359186e39a89ac8c331cdc4d646178e6626b230ac0070f59184e35789aa8c231a4c4d4435786ae26d2304c0010f7912be13e895484ff09fc4bc4281850212ba2bec26d0af917d643489b48be721944da42ef82c20bba056c4bb134202b2142c001050917c643389b48a63000c29843cb84d604fa1acc359136909ee13d83ca806f099401b41ad835a26aa1f9c3f3136d0fee1fd89b687f30fe44db43f787ee26da0b7c27702dd06a60d489aa8337066c4d44199833226a22f7c26b0c3d088611089ac8447088c4d64279800e09e2112c22513590c2618489b28bdb1a3c4d445eb8d2226a22f4c68b13510c4618889b2860f0c1c4d9446988d226e22f3c5ef134d1796134853a8bc717cc4d345e18bd2269a2efc5f1134d17762f589a689ef1dac4d7435f8bda269a1a5c93b08fe23ea027c04f09ee26a215ec35f06962d6c5ae828316762d0459582bd161e0344588434b86962cea2edcd4509ae351a0cac1951351173e1cf88b9070117365eb86bd17b115e62bc8ab886970d2c5a2456d8ada381a2e5c56d1c0915a62b48ae48aa3154457a45c9936a1f3c46588628b8f378c6f28443136d17164d982a7088214522e1c43f0866270a2dec9b5073e1f3c43545b799e60c7467a45b3984e1d1c61445af9a8a22446a345ad984e1d3461445a993561e6428386b08b471b240e78263000a09822cfcc6506c2318a2cecc35186e309c6148c1b1422304a2cdc731135916661be89ef070d10f621e89b28b2f057c1fc41af835e26aa2c7c15d02b626b43c989aa8b1b223444489c48b0f20cc41b83ed87da26e22bfc0f313b203ba2bdc9ad045608921c5c38b075e0e1a26fc43b02ea106a1fac7f909d2204a1dbc65f0cca095a1b0c9af0f3a269a1a9c3b7134e0d362b185e88327064c4dc430d8292081217fc0e301f6204216fc361112226d2168c50d059f0c344d942af8cea19dc12b42a987ea26da147c26509bd0a36338866904ad05260a486311351058e679832d19e9002e147857b051a058c15a8b8305520d3417f800b055e0b3c1688b6316ca0b7c1a98b0f16a22b8406b435395d22bf41a98b1116a62bcc2e989a686a72c2c57c8b09163e2ccc59d8b4885ff0bfc58c835305062cba1a6c35305060d345998b4b00162d922bdc56717590a3e5e08bbf0af62ebc1478bb08af70ad45bf838907460d8e2b38baa856b0d8c2bd834b16960ad41a68b348af72d841a58b4516750d2e15a8b31165e0b7c15ec2ab16290ad615582ff16350aae1a5857b0afe0ad415e8579055515fe2b48ae68af7154457b4579936615e44d38ab70a1a2ad22bcc9ab156e01ac55a457798e2001c6394575995600146564573936632e41668cba8ae3269c6bc88d91af515be6ed893d1bb115b6701847f1c0115ae70f82811c410d3e71380091c510d3617f8b1f069e15441678afa85ff0d342b5856905fd15ae2a88af88ad32b8404f8ae28acf2e844d78679174515964d98c9f193a0a9c4db424d984e0934614455195e212ec579454f89d61a4a2a3c1a3032e23e229ec8c71186271229cc1b304c514de49a89308a6b36f42008dbe8a6703f4131452f91fe2974480452d90c226d20e8c1d11385048e4d584f902461aaa295c9ab0f3e18dc27c446d88da26e2294c9a70b2a149e3cc85e88a4b23b447782568a471a344d44521800a244c206447f92c211fc4dc4107934e17b4083851f8bf2098a0ecc1d703b2094228ec41d0842270a28dc22d028e082a28cc3db07b2094228bc41f0846270a28ac9b30622144e46c89a68a23208c41682628a1f26d44338a5d10d1041e4d385ed020e17a2039c9b700e601ec1fb450590c626d227fc22f04c113f604e80ea89f7228c4538262840b08144f1820889f31aa44d544f587f628041fa44f38dae1b4c4e244dd8daa1b6c4e244db8e9e1d244e244d98d5e28cc35644d7913a225c131430b861626ca26acbdd17e5134e6138233185113464438a3b1101133e4d786570ed5111622289ac899b21ac4da44cb910e28f444244c98c6e1cc2263c6250c3d1316082810b0bdd130e6f6827d1bdd13063128256897f098c3e4886a897b295c4ad44bb8aca269a25ccd171a5912de6c2827b1b0d125e7068496896b0f7c44044b1879a119a256ca1d08dd129e39d89ac893326cc21d830a8893112470b4497889238520c9c4711416119a08dc1930235123624685ee892b06ac0d98810891b28cc2f8448b93521de4331848193521a3409b868a88cb04341314461936610d4186445f8afe14ea228c9b308760c32227c47d03b611b2226c47d08d9112e35b86bb13891126708827f1c2504564d385e9147e17aa057c11504c5006600c80ae888b046408b873a885b18dc12b4427822204e413141138226098a20cc9a90d162934344411b8236095a1e0c3c113690c3e4d9830f142a0c2a187c30f1365105e4d487790cc626a427889390d15028605085511369068643e81a1110510560af83f087fb1b3436983de87df0f341f6c48908cd0fae24689731359) (ReplayFast.packedGroup 6 0x3012403c9ab135a18d4309813d094d20164d589ad0c6a187409e86129003309c3aa8c2889f7351427d8d468ffb04ac130412d8c3204b42cd47fb899a043c28247f391d61fc63e789350f011fbe16582c504a11fb65eb86c317b11fae64687d1191d1fa66b683ab1add1f9e3e789048fb31cfc3ec47e5946220623f1c54304ad1f860b5821d13890286050854d01d51f765a98b510fb704a409782608fb31d144e247d39a521f1669e8d528f7f018c36f42a5854a0a123dec0e301a617723ddc1350c251ee61ef88828f6f0e541bf47b58c4e095a3d9c5e901ce17aa3d8ca450a451ebe6d287ad9b6a371216fc2df04c11eae32385710892172c1b18497069d1ea607080fb0bb91e9e3a182628f4b05841f84383870628641bf47a3980a306a3d0c4ef12721e7640a8a59102d1e6e0e188848227269c2b188830342044c2f347918e8618623c7c4e904ad1e1e3a1855b0c311e0647d813b12051df607e852289c7138c1474771935a18d43a0861c8ed7059c09a861c86bf178c51d835e8ecf24d43b2c7cf01ef204c07b881a897f26d41e083df0a9612fa3adc3df04c61f242fa475988fa11a23a6c9b50f9e25a4282474789e224ec409473b8abe179239cc7cf0c5e0d2a39bc9b512d2172239ac773099d1cce404880712051cc606680cf04a1088e11089ff04451c960668723819e1b32333c2570cce0a3a099c62d122a23e2098c1330262270a342c95d137211fc0ed846c8cd7139c14746678cd6199c12b467f82f20942330c6850d0214ba32ec6610cba095a33dc67b0cfe23ea390c4e9051d13f602084fc83b309440ec871687af23d44dc83d7136d1c760a2871b82b60f2a369c0cd0da51c5e0a2871582e20f2a084c1090222179a37dc90312021f2c3168262835724040d588fa8def1f1430446f584a2076409f45538aa614ea357c2c1019e1aba27ec25309f91b9614582848dbf01040678173006d1b764dc847d03c211b2227c44f13711b6e3ca89ac8dab07940f182508da7094c04980ea8d9b0f541e9825089eb13d44db46b19352094c0a281948d5f010c0bf80368d5b16442f243ab8756232c4da464591e223cc12b464384960802320cd9f1b5d0ed66ca8d71076918fe6a58d5c8c7b348469a463b99f2343a318c31319c5168e6668ce28aef333467445738aee15ca2cfcc2d188515e66168c488aeb12a460b456f9802305a2b6cc0118390e4e1c98bf286b70d6c5e7456b976a2f3a2b2c35b17910e9e5da8bc886eb0dd42cf8cfa86eb0c4c2ba8ce4862715941898375074e32522b2c565199d0c4e2b383130c8a316a2b3c5010c863112280c4ab0c8230ba255c4a90c763062254c4a90c62300a254c3930af22fd21c9c3690ace2f7a1b4c35b07262f2a1adc36906b62eda249c6c3038e168a223c7a10c7d10464708500878b25d431e4275930e1f6a0a6c27502990cce1e2833285330f1414c4071888e01c214bc493052d103e2558410866312ac19843898952103a0eac4a903a90aae155838885e70aac5a082f30ade2d621b4c2ab06d215ac5a144c3898615b2323c6470ad91aae6dd8dca8d5336e46e546a59b76372234ecdb91b911a4e6cd8daa8d23366c6d4468f9ad21542346cd431ab11a2e6a08d588d13350c6ab46799a82355a33bcd171a5d19ce68c8d2c8cbf33bc682465999e2341a32ac3b119b10ace62782b28ca731441594651984a30e2327cc23187119366128c3a8c972fec606400b80162faa1d1c00b17d10e265a0836885570e241558b1687132c4c596434f9c320d3a1b1ce191c390ad615a8bd285eb0ad45e8400b856a002c5ea42bd85ea2ee215ac64b06c60e8c1c482bd056a2e02325c2f51779192617a8bba869f386c1a744499c1e11222b6cdfd0ad9172e6fc85ca8987375c26146479baa130a2b4cdd30ad115c66e885688aa335dc2a843b99aea0ee225bcd73096e15c46bf44b7896e362a2cfcce10aeb159466543b199360ec21d0cc9907410e6e64b839a8ae7324c1ba4565874e15cc2ba8c910aca32822bac575195d15ce2b98cbc85673184159437398be0dca1aecc5d06b915de62c8312874f19141d3857718ae167c63345778aee31d2322cc410c8730ac320cc150c772ffc318cbf10af32f6c2b3cbc707270d6c5d9436996ae0bca1adc56f0ace0e4c1b48b7916aa0d6a2b3c567174915be59f856b96262ca216ecaa705b90eee55282dc869f0eec1a7856b1c490d3e1a78e2c87770eec2b7856b1c4515be1a78e2a8987130c6f5856f1bc1130e2618df48ad315a46f4856f1bbd15a62618df28aa315442b88d828aa312dc6c743b9877215c46c043b9896e36321dac3b50ae235f21dac4b71b110ec61d883b50aca32a21dac575196d0ec62b98cc487430e841d88565194d0ec62ba8cb4874315cc661439b87360e842b28ca4874315d4659439b8ae633021bac37507361594651439b8aea32c21bac573197d0ace15983750b3e31ba1bac57718f90dce1dc83730b3e31b21b9c57718f50d761da835d0b3e31aa1aec57718f10c4e1d883130b3e31a2189c57718ed0bd617a83a1057a2df41ba42f58ace2ea2179c2f307360dcc1ae8b7a85e7159c5d342dd862615442b482f505ba0bcc2bc45bd91b2269a09fc26b02fa056409f454f872a16f229dc2690a7e14ea2a2c2690a8a14ea289c51311520e0a263c9a90d72))) (q (q (ReplayFast.packedGroup 6 0x1cd44d746e98dd2150c356459782e21c722c0c9b70912165a29ac7f90b010cf61e9833c854f36f46df8535054d26361e8898c8be317c44da42ab855626b24abc4a508fe255c23642938fa20a4a148c7d1133a0a422b5c6490ad5236e46d89ac93ef1f3c49a881293eb26e428c846893e71464142486d8f9e25a443649f1879a26da4f6cd65077127ae12b828d0c6e1b8c48b49e98d9a21d24f3c93909e2204a4f2c8331371245e31385ee8b0314242c047bb8c5a23ec47e891702ca1eea22fc54108bd19964d489c911e2199429249e3809e17a23a3c7cf0e8d1436347869086cb0da44a884d5037a2f0a035c3650b5e26d2025c06b0a1a26aa01fc03f0096081a4f0c0990afd277e6e085690b9527766a789db929e358425b49d9921636fa111cbd709ba2f6202dc2231359015602a805b040d01460288059040d218e35c886293af1bc4377825693ab059413143659a8a0d946a349d3804600843ee49d18f2a269a4e7c5250f8e18224e6c0df04c518fe67a8cf3064e26ca195c32b13650ed631f83b4833326a40cd89dd0331272e30c8a4b0c352726317893711f50b3616689b280a7080c0298208938f26b460885b31383306c618477f935213c43bf47af929a1eba27fc22d09fd26fe026825301d111ce19b847d08e502261f8808907f113f61ca80cf09f926f631588fa937726ac35a86350c2526c64a089430b1926964dc848903b611aa41ec9ad112a04b40894839907220f412b49a3984e30a42d6875713890cf619e82b785160adc43a459d986e16746088c1a891b12344d349a190b6200413142a7880e270a057c2a7136d00d60968619015e2202018c031006a03a24cfcd651b6a0ee44cdc94d1b49260e4d481791305266645289b7132f057415449958a92098a4c9c9b7086e0fc24c8c9b7086e0fe24c7c409136d26360be871a9317052447c49898f2a166a4c1c9a9084a260a4c3c8a5000609824c2c8fd148e240a4c1c04d032925e60a2825304051f5e3eb83f086530ca44e149778fae0fea4bac04904c105460a88179079525ae1ca833b0705258e40d80f70362098a4b0c0eb00a203b20e3cbd717b2071c0e782608a3f17dc28f4077840601dc103495f828605441e548f1935218bc49b85e880d701ac4d948c5937223c41ed88c50a3123c64dc847d0c3e11c40ef83be918b0efc36e42a7854e26ca460c2831675221e19c87b68f5711f41ab45c7936a221c2f945658b8e36dc35588f10f550e4e2c184f685bb23045e182dd164e15944d584d511560e4a15ec8c1178a26ac4d48bb1037a0af45e68be08fd3171c3d5468f8fd21a3a1dac8c50fd20ed225bc7e9096d192646086488ae71fac2b9431391821fac16e831319d10e6e3f5839a8a03230416e850118910e863f583a08cab1fac32a42f591820bd24adc8c105790d6e16e88c106b50ad646082b48c630b7446087eb0c6115d646082dd0ae912ae46082dd09550dd616e88c10fd60dd4687495585ba23042b2456791820b742b3495385ba23042808c4292a3230416e839286d3230416e83688507230416e82828953230416e84a91839192e005864a8c8f171c32344c38b8e130a2b4c5c70ad115c62e385708d2723143494691918a1a421dcc7e9077115463f48d6b0aa1253e4628d96929b23146cc458b8b12162c12b467182ba0f2a335c399005d08960af82248b031604338866a9297134c61a48f7934e02f42838106898f26a426384eb0d7223da2f8c5f314b217c24a4c08d04c124fe4d4861111ef291c29148f5984e092c61442c3857e0b0c12848f3829218bc10548f19b8e36b46d8477f8efe17a2474cdbd114a36fa473c2dd11820da426a83930b9a2f12472c3170632270a471c3bd05420c42270c09d013e1412078c0ed13c603c2147c50309c20a3a470c099045e082a46fccdf1366340468188dd8b6e339c6638cd091b7185c529859a85571e5437882aa91b30e1c1c182c50e61234625289b912fe26ba467c40b136d01960328036917f17144db43a38f8e23ea005c8c10746233c5e188cd117e002a467c2f5001523360de8bae918b36441eb8d9291832dd40a48b768b8f171c4d948bf857a0ad23adc75b136922f6022803f01dd22ee21a841a915f142439048ad808203aa455c5cd1761015e21a83f08073015c01c80369153337c67348a5922a244c13147cb8f96206c0d988f8914703fc0648256913f06c40ce887e8f0f1e1c4d6489d92de25cc238489b808200da44cc0df01f2177244bc0c9018e178244ac5e701aa17823cdc1a30f351e4613186fb0f9606cc40d45fd935a155c3c845fb8bf617f44e24893904224cc40d4887946e133243cc55d08bd10664d4893b0c5e106243ac2a3050921ae0d8819d1101180e4d38563022918063018601138921a64d586b50c6a188a3f2c7e51035219e191826090cb26a435a862905ae28c430848638d6a098a430c10b020a17720e2cbd7038a2f6242dcc270ea230a2424c5cd178a0e9a179cd251a72353a155c55d0b350a0e155828305e5211e0fd89c48777013c27880ea85bb0eec02782dc908b334467346d197ae1b445ec48419b7a24546df402f81de00bc07541bd97ae06f45ec483f87be1342154c9b7055228541fc477d89de1df43d0483b911e1564441482d9b4236c2414c363069d20965eb86c917b1205660d880997fa) (ReplayFast.packedGroup 6 0x159e2b385728f5b1eb43f44ad39b7a047c6df4ad1936e10d44d947fd824a1ff255ec7cf126a2af21d6c259075a28da567cabb0c792b361f2837c860b0dfc1c083e5060a226a39bc399126a25a439b854f0a8629b40874279849e09e2565c2571593157c3744ac788fe153a562c7cf126a25a447d4ac38c620dd431d8ac18b6e331a242c485157f11dc30f4abd8c5a241255dc5a30c752ae644785f0956f05ac0e64ab5829217a2559c5bd11aa1662558c7cf0a5913ae3788ab086a326a435c84eb0a450d1e1a38351141929d65e18a75135519a6334863710ad2ac62b08a1494eb255453a4aaf87be1524287474d8b06269a2a6c54d0e992ab646487cf10252aae115820a951f25fc4d74a7589aa22ac1b248798a8221e2521c2310781273e0b0828c8d871b0c36482629053051450d44979b8a34942618d390892353c41489db092e36844e74a3b984e091c61447358a3e1cd4283894b9476178a423c145079503e606a80f90c711d664dc83370eb119ce1368262839b073442345cb8b96125a19dc33b151e19ca2b2ca8f096e290c2b24365929629d41b242b386762a3c15948e7951e159216eca7512960b723f5c94b14ea239a3f4ca8f0fd118ee19d863a8627252c53a87eb0625140653a894b0a0119de19d867689730cec25c435b94ea0d6a318ca75129618c22baca75129615d2255ca75129612aa4aaca7512a9159e53a894b0acd254e53a894b12a5254653a894b12a10da653a8368850729d414144d592961352254c94b14ea12a2325c94b0c95002e4a5800b17f6303a224ca8f0891125e547849695530cec6894aa792962fe2552c94b17ed2a8e19d8d148e9b23243a64a0d937211c45068468851b26ac3cc850905191e9e3a087a686eb252c19d8a7519be0dd2550c4d31821047e525826d1149046608c811f11f52a7e00389c291fb052447e8a6313152a766198bfd0add16fe2df88129537257404e89b49533252c53a895509aa23344a84a978486270a54ac26309c7140c2714a938ade15e62bc835c952311fc3e78902951f26dc70484911c150cee684833b1a1220dc685433b936a0cec6854a8d98421672545c0af03160bc2544c16109220aa2125c2ff01f6297c40c42478496091c130494b97da07745f746f3935a304c60f894a83bb26bc37981dd1359208e679882319e92a1e2de859886e736c46a78372950b266c6da467f82f619fa541c5a31503167c2b94a7f97fa134c60289c094fb094c4704a7b96a62d44307860d138929e61a2837c94ef26cc21d82c9060d23064608a75961e03445884a73980e306c5224a71929e33aa537c9b5119215342964a6d8fea1fe412b4a6b926a240a534c3bd04822392533c09f013a17ca43bc3df10e221dc44a46758cea17ba532c14911f529760be817f07c9296e1d7838f0701295e0bd817907c9294e4dc83cd134928461ae8c31188d0dce4ed8da086bb1fac1ae42b38fd6193461082b3186a1954625865f06e612e44a7867919d61434680869d1a2a28443f445738fd615ca527c7eb06e5194e3f58652949b1fac15946318fd618c21bac7eb06e9245e33687990c7111e64d7897b0bf511d623a847903750a0623c82808f5f058431b8993135519ce6688ced10b2196468a86731a5219e469e850d1aa61a744f687af0fd1216667688de90af23bc48b4809986a16742d98808821f043c42c885712c5292e4c788cf04c1201e49e852e900b26b44038a3d1009291e4d6879313ae095c31b84a68db32f5c36c8bd8948b134c6184a439b3a36824c3c8cf130d27563d989d50bd528fe4478105110928de23d8280946333cc67a816310cd10f63118613009610f418346118c2228c42f54a35817a03043ad4a338ede1dec4e243c1878226d24efc00504c5261e4c78986932b26dc02b843500eb01d41fd43c1932a0f02118c9b51116277a02bc057136d08ae118822b138528be0b08992945b01140744a2b99e6144467a4a29945217ba512ca25136d28a60b08637135626dc22083f0944f11044d94a25888210523f5cc5504b6314a15ac7eb056a28245e642b5856a2f92504cbd717b22f145048bc294430cdc3db46058c0a287630582629437075c1e886708ddb158c41e46eb8ac6225214fc29f050912c637086eb0dda26b44dc8489066e128c25848f193521dcc4784415936e122420a4a178b22164c12b41bb837606dc4e14a158a821792509c87d14c221fa45ac8b5059a0dfa01fc05100aa00fc0614033805600cc0d44a119a523714507cd3d1b6a354c4f6899a94032ec42b589a917c22f8c0de8bc3074d0e4615c8390851b26ac14684f893ff1e542c185e693fb26a435a862b0bd527ee30189f991aa27ae2de83808097012c4d349e9815e0c1a4efc7cd0b8d142e285830687230e441c349cf9b62277a4a6c4e9102d1946613824718511936328864d184e30a460f8c131422304210ac8fb042a23fa349c47f12ba2692348ccf319ea20aa347c68f0d2515462a8869287371544348435d86ba0e6a17ac2f517c91fae15a8be68d27253434944b7929a369a1d8c4b71a96358a1d0c3a10fd60ec466d49738742335a4a7c3a119a912de25b894e8773359c1dc4443888626da248c973092226b2221c4431365267629289ea91ef00544f44151816a273a0a0c14102a10e4e4d7879907251cd605d88f68e3b)) (q (ReplayFast.packedGroup 6 0x16865d8895b056a2ff46048bc3179a0a0c1d38a91180a30842ce8b0b12e6002c32683a119d6196468d8d310f9e168440187ff198e33d466886308b432c9c68d89a904a61334287847f013e2d6c03b8cc719a23674673899b15f22b6a295c9a70ac61e4c3fc87f513ae232427585bb0b6a29b42878a350bc618dc33a888f0a0e188413140ff859a34c45d8895b056a002c5fe8c090c9a2f0c5e689ab0f26337c3fc87f513ae37dc6ad85af135203445108d1b0b422c9c46083a715223014610859d16160e8407f81db1822306c5768ad712e633ac32c89a71676158c2bd8591142e14ac52386370baa184c4c48b5302da25b45908aef139903fe5d8895b056a2ff46048bc3179a1fd43fc89d7059a034451085a1164e23041d38a91180a30842ce800b0c9a2c2c1d08d1b1a6226a412989ab19be37dc6ad87cf0b5e269c59d857b142e2d3c31b86750a562b5c310850712e60f7c67580ff0cb2200c3ff8874939b334c3184875998e33d443a40ff8ff21fd44eb84cd0a1e11fc04f80ff040629b40a486370ce916864d587931192162c2d086370a1e28d433a84f90c26223c31089cc96d32d0c4d94aab8f9e22d434283ab073a29942708aaa96cf1424292409388fe024a513c7f90fea26745134b658eb2288c2264b63944611a2590c56f150223d459043938eea0e4a5b0c283074d2d7e6808aa4961b37dc5a78a4f187a34c45864b5d87ca0fb2226c33708992c3e6d6833a95db2c3c5768c3109aa00145814b1196223492586cad7129e21d6668863199d6340433b86791619159e5d8895b056a11045e18bcd11820e9c5488c0b180a30842ce800b0c9a293c1d089ad165a346c4d2847b1b3a076c47284d31826337c4d485c3039613542b7857912e633ac32c88df09722a9433c8d3d0a1a354c4f6899b10ea349459d8567187a334c3188ce715512d6e026839901d504c65a9813116a12afe2418abe96b31a4c282463391de1bbc31086330ce92c366738aa515fe34f45864b579b3a19025a3cbc313562ec44d48aff1696208c5718b4695f32f0c4d58aff15f22d565d889a915fe2d2c4118ae314562b7413b8b3913a628c25a7cbfd180a15b45874b4d9a7e354a454c8a915fd072e5eb81cb17b12d2e2bb8aa91693337c2d14b4795ba12ac5404b3997fa12ac5408aa112a52cb623e89a4947328e42fa4b23911e2212534c0cb13ad2396241847708d51626534823f11c913ae2c484ea952f309c614824d152d2c865d889a91502254c400849389262f5a1b9c3731b812a8e6de89871b7d1b0e5eb86c317b1239e283863890eb37dc4738b231b41194e1a08874851b02c4054828c8743194c1d04a4d949a0e8232ac6530ca91126526865486c711241b14677954619da553caa31a552a965518d2885eb0bd455342b5856a2a9a527cc4d149d2a465f18aa494bf297c4d74485890a26e2539c93d152128d60628a34922f245c4d549ff93fe269a0a8c0b102a123de00888f68f07096c3c1439788560e5a371cb21135d19a637186688a9b15344da424b81c6092a0a0c3d10281052e0a4814a85e302bc17849c7965a271a2cfca73138d15ce2cf85728e1f0b0c1f3470d8e1e1c342f843018fde2ce2049c1e10126080a17cc2f905fa1662142c0cd019e27bc39887ef07ca0a1418088d896372d4c5a88b1b0fb92d160a4894a96870cdc1ca838293a327445904989935a158c4c44b419aa634c469e429d853a0a12358c795112905c64d481710d612c8e59189da967f05cc0b8825092a7254c2b94b3d986215e2596cb2d14e52c8e6a787c19a6234e239ac9a7017a1cd2173c33705cd14063e085f486bb14041ae4a5f8dc22c8a4a5c9350f9e23ea40cc81914be20422bec5590af9147e4d3851f1296041a59cc3e50b311eb634e87ac966f223c2fa4b3589aa15b2599c56f15ba13522cfc57509a6167a1c8c33707212cc628385dc965f157c24647d395461f4c4f642bd857a2a92500ca0115492aa667f8aa8939f24d438488f9114a26cc2218441139e0aa2588ccd116212cb658e8c3096570e6417b42f39aa6339c4f68cfd0aa20bcc2b24b298a0e178a592c47f0be115ee26a857b17b115565a98b510aaa1f7256dcd2515b6239a374c55d0dd12c8e3ba8b2194a213da50aca1504ad2c7e13b8a30963b16cc609457b976215ec4d44b17962e15ca58dc0050c092c660cd814911f50bce55482f313b5291652289ac896f12dc6da4b1795e2167a58ac2b913652c4e5d889a913562f140de8afc9623339c57f4b0f938e134c618457b89aa0d9421c8bd684bf26b412f857a961b354c69289ed1a7215444ee85649617312c5274b099b7a292c6df4397893a0e5c12a4b078d9a2692513ca2713552c165f08aa4960720944d04b018456081a249c49317b12bfe67e8aa88aab09dc302453b8aaa14ea57ec3a709a92bee0ef81e104a12be61368a3095ef013c026881290f31bc443c4af594a224c2579c4d5180d2bc626a856e95df33cc67a8691104e2712576c9c71862135447a81c695072a0c31d4aeb99a6339a574cce715cf34e4572ccfd15523492571ccf3064633d2570c7cf14d52b7e51d800513412b765eb8bd9038e09b436149c7980e271a54ec35d180e311c4e3cc11138e306c54e4adb9b422b6669c89dc95af311c1ae4ad589aa301c60d406d809601b212ac255146d) (ReplayFast.packedGroup 6 0x1f4a140cb1f1455097612e8280839f26b431a8741039d0bf651e84a685ef05e442342dd8a922cda159c17910510a362888810850b337c4d98cd31696339c66385b715fd019e5688066845707941f7420f8dc21e9c389420988fe2574234418786c60d3a072c9af0dc21e4c27b4067936612946e689b7135e26044bf806701ca110c49a8af507ae26b40c38337068e0e0c1f681e30509061e220898114a20f5c47688ef030e26b422189ab0d261f3c4d38ac9142e1e6412b84e30a12048c1ef870d0be61be427b4187936626b46098bb117fa2cb434987cf0b5e11044d58bc3030e2324282854104ae14aa0c3cb2711820e9c4d38b3b0af615bc4d684d318262ec44ad82b517fa302460f8c3508822f0c5e688c1074e2a4453f8a4f0af225cc005864f074210fc4d2847b03b6121421981311a622cb468d8df71ab6337c2b38ceb0c7e19643188cd3187a2a02072c9af124e03940c389690c4e252a0c3ca6d1592269a072cbb112b626dc4d9844117862f344d58433087e337c49387f5059a019c4d68489182626bc4bf8df71302356c52889350b5e110c6e684a5056a002c4d48bfd03b6134c6048b650c9e367460f8d1b186a269c59d879905060e9c5488a7f180a293c1d0818700ce26b42698c131762256c15a8bfd1812307c61a800b0c9e26dc4d9844117862f3459d8283074e2a4453f8a4f074230144d589af134e1e64252897f1302076c5b28d1b1b3a10cc21f8cdf124e0b342448df71ab625ec528897d126a16bc6e689a904d6094c1428d3114b62aac1f2820907c211546d68dbd01c9082612981db0866110421f87cf126a110c3498485134a2994535894b08f6045c11585c30c26082c003820f0b1a299a0c3ca6d142e09a42af85bb04a634c40c383e107aa1c943668dad1b7a296c555845501c9061e0ed8b651a3636742698df70f9e16bc3498485134a29ac4a5847b027604c41ef85c7099a17cc16e88030a7e15bc66388e90af2253c58740e5830e0e640728cc7164e253c19d857b1525061e4d4804114b634c41298bb112b60ad45fe8c0909a6076c6ad800b07020c1417e8cf3187a0acc663839705ee08ac0c3820881cb0e740728b0080cf019c4d941cf894e28f43b840ff82ca23e2033c4a5136e24d44d7897d14a225fc4bd898101fe110c57a83d711da23bc22089ab0f26073c4b486e1134e158c5648a170b76095c27b828d0a12096c3b68635122e199c1a985e107be013c469854f0a1e019c22089ab0dc225a43c987cf0a961bfc1e489ce80cf21b42f8833711b2019c0f1805f03361b2c302853c8a1f0f7c2d641cf9762256c4db844117862f344d789ab0f2626a4252893512fa29444bf897b130203fc2218af507ae23b44778c3d1bee356c2d78dcd056a002c5fe8253181234c432689a71676158c50b82830b760e9c66f8a91180a30842ce8b0b074214ec593857b169e2b5c4b98ceb0cb2237c0e781dd03b607840ef8c11100a0a143f7856f07be2884329850f04a20eac13280410aca1492302c7d912da18622d6cb650e1915962a280ea839f34c45d8895b056a2ff4604844117862f3414183a715223014610859d161626ac2bd8b4f15ae25cc005864d074233ac32c86770cf237dc5b288e51a362a9469e8d5313da15442b289db1a9e34e469285ad16ca346c5d8895b056a2ff4604844117862f3414183a715223014610859d161625cc005864d074233ac32c8433087e36b46fb89a9072e16dc09886311b3a334c4cd8b391b6a2f5c0e78bd88b5b331c6688ce70c622d5441180bf10022d1c2d0cb530c0a2d420e7c6ab039e1fa45698dc48a7713ac29a82568a5711044d58535134d03fe4d789b701fe289c56489a681ff2ec44ad89b7136611045e18bcd135e26ac3c98cdf0ff21fd44eb8927059a30f44c08d5b12f625fc528897d0886373425282b5001626a45fe8c090c9a34c407f84f70a76076c0ef8c11100a307c1428a21134e2cec295856305062c9c2dd83a70af60f7c5488b4f1012293c56b85a1074225cc67586588b432d3c5278ad712e6076c6088bfd0ade346c1298cdf1bee16bc28788030ffe331c67a8b0c850b1c94142450f9a36337c67588df154a34f46a984b90cf227b42a8856513b6353c69c8d250f9e13342878965013e2d6c6638cd1169618c454085ad15dd14ee4d789b7136611044d5879314a212946e68443130225f44bf897b187a249c07f89a70ac616ec29d8889111a0f7c31a86210c2514ee22189af14a226dc4d9844113561e4c2528dcd130225f44bf897b187a249c07f87f90fea275c27b89a70ac616ec2d78d3116ca346c5d8895b17862f3459d8283074e2a442958b270af62d3c56b8cdf056a2ff46048c0518421674585897319d6237c5528d3d1aa6002c32683a10cb212e433c8d5b13da15446fb87cf0b4214ec39280bf100a0a142448693133229aa29dc5af094a26bc4c089b31a6226dc4bf8b651a3630f45d8895b08822f0c5e68dcd14a2249c4d587930ff21fd44eb844312fa25ec07f84f716760a0c1d38a91134e14ac593857b169e2b5c66f82b517fa30246028c210b3a2c2c4b98ceb11be2a9469e8d53001619341d08659097219e46ad89ed0aa2158c6fb87cf13521684392828504d629b42a2853b12f228ac23f84cd1006331c66886308c431afc36089c48b77269c4d580f91651)))) (q (q (ReplayFast.packedGroup 6 0x121c28e40a7818602b4529869303ee262c074877913a9025626883eb0c3e11fc0fb85c701d100d62de843b136e0f3425182c914ba106c1a289370cc61a340ef815b0b2e26344af88e5029200d42de89b7015e17141fb8307012e0174217840d04c2029c48a826d109100d614d83eb091200d2042c43b136e0f3425182c905e2297420d834506820cdc49b866303b2158c3ca897f0fa202143578421083a0f940ef815b131a257c4728149092e12641f584891426220c05783df07ee2aac047840d05260a642094085936e0f341788341068a0cdc49b81d90ac61e544bf87d105220a5c2188085012a294c51280af0996284c49482fa812b128c4db83cd068a24dc33185630f2a052c1f5897112da187c23f847b012a02bc265888905f623bc4768a1710ee18ac47c890902ca059c09a8a33094e111c34a4095887626dc1e684a30592297420d899309ea056c04a83e50f7e10ba14dc9b7079a187c4c8847b012a10ba01ac881111a00d427787b30bda1b5c51940359102222c01a83df0de20a6a424c511065d1a361a083e50e62018c01b86df009e1a3224cc61f1326264423f80af1316132c44788a4892f1ef444c85ec888f13a44eb42fb88fe0d2c4de862507be21dc3d487a10fea285a0a5c9b7079a158c50988830296158c3ca86ef0de21f7c1ef862b0535052e0a5844685372aac2978a7f029b0fd4292414b8ac6220c5098795079220f409685910b260f7c29284ef0f521f7c40880b710aa0a32042c98105e20d0419b8291052e10c414d814d198e10ec4db83cd09460b2452e841b1a360d1449b86631b5a07642b187951b3a16bc6988d5b12fe37dc3e881dd1416077c0ed845b187a0f943988c1100c600e436f8037175e013c4ad88f1056a2ff40058c090c9a307c224844712e225b40a580af010a132c51d888f11121a3461a82fb16162cec24b8dbd1b7e23a448588990931125e6798cdf129e0a0c32f8ceb109212e46808c050cf22a9460d850d1a7a30c434e8d5315ae27b4668899b0b3e36d424b414b932a264c27a814b02c2023c04a84a7048e0984217809904b20802346c3810b9e0e74408842f06560c2a2cfc2fb19e622a224cca330a45111e5098989015e28ba178c9b7079a260416484a303b2158c3ca897f0876064c2cc83eb0b7a284c05782f107320e0c0688a93059e0b6a178c9810592128c4bf89b7079a064c1f581d90ac616642de8a13091224dc3ca87d11572331c4c084a30592166459d82830c920ad4005897f136e0f340c983eb03b2158c2de8a13015e122460883af090e10ec49b8dad0f2a36742d78d311ab637dc3e882f103ba262409683c9187a05841fb808f0196189408e863711fe23ec5e28401119e25a4429884b179a1f745fe8d1b1812193460f8449069203443a68383164e0e7454c8955152e15bc5488c351502167c5858ad7129e334442c8ced16962a9432c8d251a7a12e469c868d1aa6353c28689ed13b6266c6d08db51b621aac6e384c3030e172c2b48dc30c820ed431e844709de1262223c11f02c6111a178c9810592128c4bf89b7079a064c1f581d90ac616642de8a13091224dc3e88469041224a41784ab9910618ec0ee86ef04121f7c1ef89cf8c562aac47c47df89de1ea444a879d030a285a31dc883107a04b406883df070613bc3d4839f102112663d48810888f2d2431d4349912a042445240cb9062158c3ca83c3142e13a45348a930212032c16785110f390a3647d89850c4a068c50b889505190bc641885630f2a0d2c4c289bd0c4a068c1e18a17112a29a42f382f10a12109c3ef8617088e0bba146c10904c5022e042808b059d07660ec83cd136d07664e7893b135a076c25182c912fe10ec1a489b7144a160452983ef02be01f423d834314ba0a4420d8297012a10c421787bf03b100fe04c803e827f0b2449d894b137a052409f86f50e62018c01b85cf0932013c3fd828c939f260416486af1572128c04083db139d2ae64d686af0fa224dc55c834306821bd40a489b70d2624a447d4ab9894626b44bf81db07de26da555c13502ce185a549c04b0bc10d5612d877901d50c164a7830486930d541a4846894ff21541ef862b11f108964d68489044929be042808b0a29270660289c115ad108621284de875b10841d648498ad62c144248a9094d31e541a64a47817e031431589d511f105f60be8250946b13c449c8a6d10251abe03186ae944f26341f249cf8e620f9a4e6c4a512fe26e248bcc31149d237e3a889df048d16fe46485be90eb045c47d430599d60c12436c1390a5d20a605d862d041d20762c18a5e8fa723043e941038206032429240ed809a0e64076480394c229ba3ffcd010ced1fa654085b3167115d659c85750b662a023e9c56b160906360c68a688e6b1f3c40947138f9e207237cc80111ea124a365caf701e51b1e2a5852c8d8328c41368a2a8d7f0e9c460465397fa30444d68a910f462bb2302c56311050f0630283c08a6f29b429b463f87be1b1c2c64631858a194a302c7c90b8d16b66688ae88b3b26840018a3a8af7269c59d857a839f26b43c986e1039d159e2ae85e088e7076c239456592d20f82295c4250a5514ee2bc8b1d06b914ae0268b2a8a1f242c2c643e18a962ae21dcc7fb12c613321b1c88f0a7e17c21a7c0bb0e690d1e6a783b8867725cc67543059a02) (q (ReplayFast.packedGroup 6 0x9360ed8c10848b12e433c423f8ea6098a10cc49b075906be18a831b035d044e44a811284272d4c2d085d70ba61e6a108cc271852093451d8243064a0ca20b3c16705fa1daa0fdc73106fd073636886d904c506fe3b9862f0bd506be1228588831b152c107417d815e14520b1caff050a2b8c0b18a3b150105b63c5858c8297218c359413f96a618345a840c38d7217b2004c00912fe26e2004c9810011025644680c2801300244d3406591921d1a004c97f00120f344db4039935a275c4c440198f8e2722004c0090d5e00641a08343125200e437a8149029500e600c8a5d00121abc1f2834115f610ec4e682c91252246c497841b084200e404a89cd0d5e29741a0891b125e2bec1f2825b0ef21d8c3b089ad0ac61e54135843b0592106c1cc86630f9e0bac17180650b7a22fc28a830b02a2012c02e87210bc6095c2a280e9025204fc4db414b92961a4c4db40958cc60e640a589ad0f9e0b8c0b680950b7a22fc185815100961c844eb416d935a274204ac5630f2a198c44a89b7012a26340ad818d1075052e13580d1142e0e040a885bd015e26dc4c6815b02921f5c1fb88070f660fac41d88a4827f257c065c2a104c101964d685630f2a225441e81bf136d00664e68193003212244db4019801200644d680ca806f02bc1fd4009806e27340be8929136e29741a089ad03b60b2421d87cf12720024244815f0d26269412f8a6b11f611ec0a48581053619c43988a5a806f0b244e6843b02fa29744be892912f6106c1a18341066e1f3c49c80390cc600dc0ed806503b610ec3e7876f029616f409f8693136d052e3e789b70b02289434980af14d6143c265406580ca16f4469813f08fe25a44b2846b0432086c10881910966112c26e81ae80cb158c3ca87cf136e28944d280af099621f417d40378592273421d817d125224bc3e789390072198c01b8065016e1bdc05789b7039a07743b0814b0b7a29dc02e806307ca26340ad859702920fdc14688fe829726dc2b1879508760b2452e841b066e1f3c49c866315261f7c0a5816d012a0fac43984c5164a187a0e6c6f7015e1f542b18795039a16f445f887b14ee04b430c804b0bc6044413185110f4107363ea80b70ac61e543e787df107a179c1f589770fae05842538427069223fa032c9b7007205f401b87951272198c15280370f2a0b244e6897d125225ec49783411272198c3b7876100ca1f3c2de88d3047e173c067873115f609ac4c6814911fe23ec10a885d0a7a1cec0fd894d04ad01962b183410f9e24e403280cf0e6220f444a8afb037d0196164893914ba158c54981cd06821f3c135862507ca1cc410a86df00ca013c3ce88130bda084c29e41cd86821f3c14785630e76151412d87cf107a179c4b681cd0cc20eec55b839f0fc907363e7879d1026073442e8732851f095c132828f07ea2bec1f285cf131a056c0c68290854b021415289d704ca13a41f2898d0b2e2ad2152c66309ed0a363d9811e847f1f3c409881b0cc21a040fd8215138906fe4c6815b031b0fac24c416d86821b7c0c88afb144d00de2b187950592273421d8a5d12fa24a449783371272198c06887690ec6063450b86f70faa06fc4db87cf07d625b43eb816102b6129c1f280630dbe00dc027879d127e204c109816d0a7906fe2b187950f9e04b430c814b0b7a21bc2e780f708ca17d20c6c26b0c4a0f9403186df13c600da0bec2c9139a24e401c8599032616f41f5817d0f2a158c50980af144a1f3c4e6863b03ba1da41048895139e044a0bec9ad091226da01cc9cd068a064c01c89ad091226da01cc039068a0064065414f93aa2402065c5630f2a27340c983eb059210ec1cc859906fe16f406880cd14262a4c05782a5059e05f420d82e2807324a41a289cd03260ba42b187950f9e0d144e6819307d620c421d82c9126e006401c81dd13ae1da4234820909d211dc23d834b130a26f40a480cb0b7a1662065ca13112a178454980af054a068c0c684510a16098c409879d06460cb4193832b076609b44658261023e270c1bf823f037e053c398403987d6158c4e68345059216642de8a13015e1e544db8a25079226240968161068a0b2400c89b711ee158c3ca87cf106210ec4e689370b3216f450980af051a032c1fb8209109609ac31281e115f61cc4297817d007224bc3b3811e85d326b424489b6829f053c0b7403f89fe00fc13042178bbe29042ee4211842e084410241c18382098200cc01912fe26e216cc05d06150a6e20384011385030e44483df09de030a14cc9db15ce353a14bc8c914690026247826700110a5603c8200852702bc41f42918b7a20f213dc4bf07be28e2124c3c3159505fe370879509ed05f60bf817c834f058434f81a6848b0924122826084831b3c2c641f7879a2afa0f8c1df0b2d076641589c4818713cc29140ad8c2e186c52a89ac814f27646de40198032269a04ac095130a14bc23f862b08d6098c24881a0812b1e6c131862b13a902160ee84f6806b0ecc1c0401993020b24251897f0fa210ec0ec87950ac626dc1e68663126e0bc419b834306820d1452e841b010a16f44698a6f11ae0a4c14a829700320cc42078431006a0e64357842105b20ba41c083e5117e0c3c06881df131a257c025805d0bc609840948099012a09b40a483cd1116224413d80a7079a23940f8824108d6) (ReplayFast.packedGroup 6 0x2bec000899c88c7269c3cc84f4859718dc01c424d986a093460f421b91820e9a0f4ca8f01ca064c38084910ac618720f3c00f002e2bea0cfc7ef0c762b320cdc491043505ce0b982bd12022c4c1418b3a82e726bc0b98a0105062cea0b9c9a712a205cc16589b282e701a44a88011120226dc3988c3d15ae19ec0cd866d176226a40ee81731786257c1c988c1164e0e9c2bd419b80220994006819b08ba118c1be83cd11821edc4da84d512d218143fa87b5038d066e5fe895f03b630145e18c11183630c461381e903ce26a4020889b033e066a4bbc2cb1365257e5d8895b179a26a40ed8653074e0a0c59d495983b626b24a9ca4515ad25460f086cd136d1d365fe81db180a30f44d68c1118362b5c56f8c308d372f345824567934e285c2b3825689ab26cc4b4806904a22c4c2de83d7176226a44c087310c760e0c5e189a7074e1e6426a857b126a2f643f68b2715ea1a6c06080bd018a0e7c1cc87908d371a6c3a68106929b0b0c4a2c39903f5242e61e8b0a9203076c61e8a9c8ec326d426688cb0ec1239624489b691c726bc3cc84ce91bf25fc4dc48db935e1e5437148d5983e30d245fc909121e271217dc93905f522a61718cc6869b269c3cf834c8fe725743f9414b8cae052a339c6d90ce5086e0b0821b131122864bf89b8851b269c3ca8563051922464d687950ac604b243ac12f01d11c5e4dc848909590ade19c82b6853b2d744dc415982b21c5a144c289053921be315842e85b326cc1de844105b21d1a433c3bd05420b3a2bec5490af9081e103820b08fe2d12432c9a9126e139432e428b936a027423e828a90bb26cc66f8a310cbd216646985e690ab240c52488fe8eff18bc34a435f86be269a2fbc93b0c5e1dfa04dc129013603a22bec5f7111e15f21fec49112de187a120c3fd0481212e27389f69093269c2de856313fd20fe33689ab0752198c4d442bb879a0aea20cc9a90ee6106241ec9b304c20ba41508514905302bc03a453381f6098a138c62f0cb909be5258a6a814b09bc052836104e109be1b0826e892b059440884950a65208607c8b30861713a4185481d891e26ba404c9a70ac623543ca85950bcd19ce368867303811fae4c089ae8fc70ae401a47df935a18dc3c987a705f91efe4b487451142243413f47b98bb6000c16f42bb884a0aec45d432785820c9a08ec11d10e91e861ed83e48ed718bc49b81aa8ec317cc2e3809f01d51d4e25d856304411d1e47182608e7700241d489a8808b011402d473781020d5a236c9b916c611b2399c8c909e224ec389465d935219742f447218f26133a1f8c8c107e10d963f583651351124624889b68def030405f85a1134d1af62698801135917462c18549119217dc27887790ba116164d3858511aa1232333c2570a12199a17ac2f517ae0ad44ad8bb1175e281c5ec41d3935626a435e81d285db013c176441d8732107204ac0951351101e39b89b486bb101c1ae43c1936a23241e0427b84f626d2223c951088d129e4a884a682c7058c4d9414d94c6053237aca4713511b5e06288288d9f03444e8469f92d22af20b3c13502cd07de0fb89b8884329a44d34393872626ba1d4c2bb084109761d4825c845708ac4dc444d889a26e2346cb65137114ae160852a8d032afc4dc42dd85ba26d21b1c36313690f861f089b48acb15944da467b930226ba337c8e51371198659689b88c87110c4a241e387aa078c33844ad937212b4233461d939626b225ec4bd13710bf64d682fd0c390a962de82a4842f085c4d3463b85961efa318c75511bd18361e9863089d720d42754605906a2b22289c39f0a250b7e16f8d448bdb007c00d81c08bc3009401081c08bbf071c2c045dd809e03aa2ebc311005a0c1a2e9c1dd08fe2564234428b851626d22e2c2770bb50ab631582ac8b2f25944b389c487e329d41f84589904212ba2bcc9b915f61d622a2c9b707f6280c1fb448b935224e4278848a836b0abc12b8a6d142e1c820b7c22d036a05ba16fcd4700d60b7a293c9a70a12164c293453b82ea26a2145c28b06ad065e0cb819d102d0a7e144829e8a3b26d423e833706ad13d640e89ae835313d44db41a7834e28140d444c793521de432b84c68a1f27cc128450b939a26ba27ac2a1144913ce33789ae87e32f0c4d589a9175e173457e407580ea0fc20bec88302fa2202262c9b70912265a1f5c3eb12de119a259c287053d129e2238ad6893323d40e04243849e090c10344978fa224ec47d448f935a1e5446d431f84a613fc01f814704090ac618f881f0561119660286f318422022223c8c10c922f345828c070952271c1ae43d187a20f3c39844319352195c432442f89e224ec34a4427935206e40238b18883b232c1ca83b8881f189c3f1440d987a1122203c4ab0a75100660989528777130c2e589cd030d071e1eb894a838b235430241c197ae2f640e389a90b9a26ac0e281c086bb23043248bcd160a0e9c26a8b4f17fa12ac1ae8aa10af10eb64d383eb091226b42b18112869302bc1f8433194da054412b432d96ae370a195c4ef127d0ca63288b1a864f19fc212841a864704b43dc431f8fb22084158430b92761cd20ecc82703b10bee278852285e32a5c18f821085d30cb443340878616021c18342a5815e0c1a0d3c361034d0a6e04c8642851f1f1c33d428d91aa044a142c25316b5))) (q (q (ReplayFast.packedGroup 6 0x112537c9f317fa119251cccd114710d464d4893906a129a64dc8afb0d1910c64d4877308611bae1cf83808aef334c2bb461b81a6205a1f9c9b707e6288c1fb44f3894607ea14ac7950dd501ee03d82948303060427989aa820f269c2c1810689eb13d44d741a78c3218740d3861a94c736f44888dbe91ef109447b4a31946226ca443c0cd110d29562b5867b1761293e2e68a4996c22bc242dcbc310b519ce3398af0948f354c69e8a27948a0c2666f8ce6859f0b3c50c830894132c2c538456b8ad62c145488a090435281e15c89b293c72cd45088a2f11cb134c16a480d93b61ee46a747e7960a233407646d395e223342b743cf879e0a8c02b4545936e10d42a2463f8ab22c8a2eac93b0fcd166e4da89690be513d63bc84ce896b2234310863e84e326a449d8270836326e42568467136a0d1425a41a5834a06c440b41bf837e26a221ccb0b0f690e4e10d8af084e313a413842d598222bc2141c9ad0f26166a0f4cc1b122d02864c080a081db0a0c5828a9114122d82050c0a1178603b40508a0916760e4c51389b91366269c0508bc503d230f459d8a030ada19345268b0b13e627345d887730cae10e406885930b222d0c4da862f05a910e60728c1309a623521c9c28316090b564b485251295028659d8a03179a028416a8b05152206f410942d581da0282109cbaf16c103b661e81e9134e2cec5018a070f2a15b43268a4d161627cc27a86d3136d02860f48c3d144e26e44d98b3b140615b43268a4d16162a344f989cd134e0e644d5879910b6281c2d986e1049a10e43b985cd0cae238c579839301a22d84593838316860b545d78955068a0134129828501da2d4c37b80a103fe182c2ea886911ca1684109875b0c3e1f2440683d710a910e637089a917622d845798bd717b210e44078b270cda0e4a42dca03179a2a4433d8bb116c107a659d8a03108e29245e281e9144e269c42d8a47136d07a65e18bc5144e26e44d98b3b1406211c4e682b9134e1f4c31d8a5103d22f0c36989b683d3278c4d683e707ca1b844db80d10e4a07a2524cbcd160a2a445b08baf176206f433d4a47889a147628e89b490b71e6427a89ac8fa726a45d785cd0fa51b4e51389b903b627344d989a7073211344da89690f9e181452886d304ca18ec29289c913511b4e4c5804d03e21b4c42d498b935223c44e4880389d2149232cc80f15e62ec42e6898b175d14763e7896910061532173c64b0cb10b561cc89b5013a0b9c16a851c940f15b4423864d0de6281a1adca0306b529166818aa492e7340c55346779a0619da0f3c97303cd29064b98cec929f253c0f34a39929e33b251acc33149d28be6198ad69183307c61b42f585ea3022432c2f51815002e17a800a856b0ad46044847856a302a2b6c2b500150d961b2856c8adf0d942b7480f86ca301a2b5c8c10ad51926460864885070a0c2b54407872a101a34ac0bf0d291f7e05488648e8f1d1c4d945c58b8a26e215bc017056d199e37387de888f285c333435d888e0d7225ec4bd136915760bc884689cb056c27241d78aba1bc4356415983ae05620b3c1671359202e44587d5099509ee277880f101609ea3bfc65710c61dfa34ac8630c521a52138c9a90ee609c2513c97f135d19663268658940f2c2c52646598cb22932502cc1111a9280e1418648940326b460984d311a927ce4d68c110b6623524f1c1f1136d27661a9838093a326bc4e7c79509e9272e17a8bfd00163024326453b801214ea264c79309912146426885107e910062558400938f2d4c3078b508c2318444d443ab875603ba0d3c9ab06c205840d3478d8b7a20ea11cc78d047122ce2de88b307320b041c049bd813a11f43f4c1df12f110063f48400932f0b041f349938c7609424c8c07b04090416082810d0c3120ce23e87c713691ac64d38a170d6112f64b48ab0894326e4419896f097900d616484a1006926364d385090f320d7a40ec56310391b266de8dbf1226263c5eb8bd90bda19cc56989a90d92262e0de89aa930b04dc0b2852e92bf1e041dc4843908626e22d1caa919be168a4acc09d00ed1b8e37189b492a32a04480c5ed0db22b7a35bc9b50dc62bea11ec9b70546289211cc23d047608e411386b71466185247bc2c10946106a423c3db108d1d4659789a68cbb26a405880a9127613a432e42338ea208cc4d6485b8d9a0a72226c9b9091227340ed844c8f6b337c4d981e70cbe2b044a746e3874a0a2a33dc9ab1786173434d465988ca2c2a329c39f0705171636a83ec82db26b417e879702d9163e37786748af709ac53643f187e215ba272c1610b1e13e226ac5d704c1118e2e282de874f26a4272893e83e30f540f84301872a07ea0f3c65919be33aa0b9cbb11352269c59d8283140215ac48089af03ce2c4c180895916760a0c5008901162626bc5d889a908c62c9c2bd83a7178626cc31d89b303ce2bec00a87ef16760a0c5008afb176224040b989af1626118c593857b074e2f0c4d984d511ee19b44d381dd094a1ed403e8a2503d10c065fe81db180a30f44d68c1118362b5c3298c31074e216c3288bc316360d9459389a70b06076c4d681e10f32077433d86e3139a16d42b1848d136616f431d830091ef0d0457d47b591ee26da26ac9b316760a0c5d88a0112022c4c4d489af08c62c9c2bd83a71786269c2c885930c76) (ReplayFast.packedGroup 6 0xf7c17741998c8a128201dc03b02db25fc4dc416593be0702070c9b503be0efc35b403b8526076c4d389b3007626a433188f1009e031c49b87730c5e17ac3d9829303ba26b43ca898107962d0c4da89690f9e26dc0e385630c0a25fc29285d502ca0f7c0f681eb01d61d841cf88370a5a064c38283c880770a4c4db89b30c7600ec0f2864280770a4c4c089b7136607744d689a70f2a158c01d89b516860f2c4bf86fe807726b44d382931302158c01d8cc70f2a19242b68c110b66193c4db89b319be356c0ee897f01c230f41e584490ee62ec40b9856b04ba34c437f89ad07961ddc3b6877304b626dc392897f1bee16bc3e78969126a331c220804b1a3625f414582f3034e3732070c9a705262604302803b0f9e26b42d989b3037a19245a181990706194c07087cf12d205cc0a689c881c3038412e856b160a2ec45e6814d178a19a40b640e18526260401d87cf13662d0c0cc8653126a034c0708d1b135a25fc6fb85af134e158c66387950c9215b460885b30c9e26dc2208cdf1ab636b40ee8cd1144e093467383cd059234c46ce85991a7a354c4f6840d1336253c6da84b91b8a1a2428686ab077615a46e08db11b42276c6a78d391a4a2bfc2cf81b6849b26044d981990ca6269c01d86050f9e25a41268bb10c5e05344a5424d9b9a06644d989811686346c14989ad12fe37dc2d789a70076331c3ca86490ada30442d9864f0c76337c6ad89b703ba15ac423824d0caa078450586cd113a34c4448878714560bca1c8c5250a6d069e0ba8929125e2b844a58427078a047c37e82fd1512069a145c9ad19ea2bbc15886fa84bb211c126890a81c325a442088e907be1b1a069c0e101a620420dbc8230f4e0bf41e487a483330a4c4d9863b06822bea0cac7d504c6059c34f403b936e0a2c0258981136e26cc15c804d014226b44d385b30c760a4c32485af12fe37dc23a803b0e4a0f2c4bd897d04b61dcc5d8856b108e093448586df1a360cdc12e833d07220c041c58b3f0766017c0ca8199085206da23ac2b903be0f9a0dbc1b708e91b7e4db89b31a6216dc66f865f02e60cec3ff867901a2158c21b8dcd05721e546ad8dad16be34f46a989ed0aa21c5401d89b3057201341a086df06e22cfc02f830f05c6065238ac5990b7a0a542f3842b0f5a36744cd46ff866e1c5437f442b9b7a36fc05388e91222180212ec42b04b91c5638083c88dbf0d0c1f282c30dbd1bfe0c984fd07a629a237dc96d034d190e366823d0da9123e1cc83e5091e0a7214ac295134d186e2838bc48bfb178458d45cf9762129a1d2c0df01a624fa145c9b5066e0e940f8809d05161cc4142448f87a60f543b54437886e0f3447b43f9859a173a149c293136d0f2e37086ce878b038430d4293878a123c3e78969052624d44a589c90f02052431389a907960f5439289b30c76269c1f289810c0a0e0c3298a6d15690f2e4d6815f0e2a26cc4d6863b12fe0a721e2c293135a12241eb88eb08ce0f1424785870aca23bc47687cf07f226cc1a08343167e25a44d6815f091218ec15483e5079623f44d388a50a060922247c293136626d424783d307aa260437244ad914a1bea247c9ad091225fc25643c587ae23ac256420f8cba14942a182ef1116083a179ccd10cbe12e45388a450cf234f4179416d87321f3c4b4893514da27dc06383c3083a1a7c09a890f12121d043e789690dc2059c3c587970a7a13344bd816c85df150c41a85f085270f144bf82ef1366123c1eb88ed11de110414989a687f31f3c4b4893513521dcc3318aa50dea262c1ef85430b350a4e19b83450aca0d041a187cf12d21b843ca86050492285c53682af04ca138c13883e5167e056c1e588fd114a16041fc83f302ce1244149448f91de23b41eb846707da0fac4d389810dc21e542b186050492285c44885fd079229b415780c709c61d1439f83df04c6123c3e78969126a190c370833716861c9436784670dfa0f22321c8f912fa241c0d9853d0e25123e247873f0e8a1f3c4b486e1126a1b3c37e86ff12fa23e425e89070a79123e1c18653073227da1e2c97f0d1a26d2177c97f159e25a457089350f9e1e044a581490c4e27244d489a7136618ec177834306820f943668b3f0e350bbe4d9860514da260449a881d15ea1a9c0fa897d0c86251c1e282ef091e1c941c18653156b0e642038ab713ed123e2b183ed07d6123a40ec441079a0fbc0ba82c9156a119c1f5881d0b32108c241848715960ebc0dd4acf92fe1a344da48f782ea23da566c6010bcd0f1e1e38a078ab60f22147c525051d1dae50381fa829f26a433189370c5e1dac0a74a4993522ebc3688a489597012c0b086a103592b265b08b16957f2cd453b4abd8b4634923f3cbcd0fcd29fe6098a7f13592ae64dc83cd09460a7223ac7ab08ea11c255bc0c707852ad616484de956334745af4aa995fe25ca372c73116850afe15f86e4954f0cec5224a2799a2289a552c0df01a6148a53fcaf314fd2a865798b3483d330140f44a9d959e0ed2513ca41144d291e66889ed1482291a54ccb0713712a464d586b90b512a3e4d68c1309a62c5a406c80d1b4129165af88dd1489270626989c094ff306c53bc4d314211eae243848313850cae4d4893b13fa218c19582628e6b02743d5457f8afe03cc1d5804f0e6929d653689f686f70dec6ad404580b2)) (q (ReplayFast.packedGroup 6 0xf044da44b38b06236a128c4b304a11c264e982fa8e0b26b412b89d70c6e0bf2192c325059d1a964d9886704c10a4e5fe8baf0ad630144d482fb06d2284447a8bfd13c6284435e816482c726ac5fe8649056a1a242328c11180a306c4d689a917862ec410d86a519be29c43458cd119ce058c14946ff8ab2123237dc3af07011be60ee81db13110dd65fe8abb03d606dc5188a3b06e91bce5af8a4503d606dc51d8a108dab02bc168439397860e4c4d5437593a60dd2345cbfd0d1230145e189ab13522ec410d868a82c7058c36a8afe8c232abc131437393ba18446d084631b620dcc2e581b715391b7e5fe86c915e22cf440088f515451b560f581e516651b1e0f581e515b91ade48b88e5146906664ae8198872726a45d785cd07250f061ef83c08d570dcc23146a5922e23d448b8a351002124c57846958d161a5455f88ab05f51a7e6d686a88d2b29dc345cc11183626b450886f913c51a263248a548ce7219437946659272214232ec7c5068d193e37b81648c9b03c44f08974820b041413142c7858e098a2f2c5e50ad5192e2ab8acc8ae337342b8464787320e0a019c03301e919163608ae48bbf25a43e78640874723b41d144638ad2177a1b9cad308c60dca13ec13104fa29ea321cd9d105919064d489c9100619922efc4a90bbd18a64f682170f890ec631e83b08c2336b44db8dc51b8e36f46df88411b62102c40645e5919a1a6a2efc48f030d175669c80bb15c905b607688cd02d909064d480950c520904308457b9b4215ea1d8cd4f0761172e3208dc28b3f266c352457b933636da2b6cd3f1aa9159e69e868a8abb34f46aa454b8ada193a29cc64b0c9d130e2b6864c8017002c32644bd8c96193225acdf70c8d12a66fb84c2891f37dc2e5442b813e1792214c4291369109e3b9877e883b222425a43ff8026221a1e7c0c50d290dbe05887de86cb1c844d742ef85de26d2138c735136908ee0548270844f08ec11388270e96136c28842b780220ada19ac1e309510afe19a82be86b70f3c4db42fb83c60d92157c1df0ab9097646888b4842f2a9c4d941e38ad6203a0cac2fb1351063649c877c82db0d6c582403b82da12940c6803b02da14742a589b2831b00ec4d689cf134d00ee0b684a512fe085c4d3860504ba06540c6816d136e00ec4d9863b047a1b5410b89a70c0a110406687250e622cfc51285810e2e161c528826b03c602bc2b28149085509763fc8a6d0a4a189c5624195891e085c0b6818d136600ec4c08b43085218ec11e86d50f9e24d44db844112d206541cf876702060f5c2c08587026610720cac21702da06344d9803b134e2604302823d0c7626dc5a18429070620dc1a183e50d9a2cfc13584c503c628940a480af02a20abc21541038f021e4201dc16d094a06544d3848f042e181412e89b312d200ec08187f914da1494313894a820726044f7839508520e7c4d685630f2a181437087cf126a25a40b689f70ece206c1b78a61106229e429685bd06a6225c4518103081e18cc29c890486df26b42b187950f9e24d420e88910f9e24d42a7841d10e221cc3198897066106560b684a5135a269c3ca848f042e2604302825d031a26cc31d816d0076109c0ca825d02da26cc4d38981135a1e5401d818d0c7626dc06883530b3207c41f2419586fe0dbc4d685630f2a260430286e1126a05b41c0837f085227642de883707ca164c107826b0492149407d819506610dbe2bd83e484bb26cc16289b7031a05b412e81f10e61097624789a7042e26cc25e8981059a0e7c1ca836f08521d9c4d687950dc21f3c49a896907fe1e4413183df11da23bc3e5852d0e12097225ec981136e26cc0c6863b02da23441c181f107c9123e4d989b7031a18ec0b688d112fe260424784bc885725a449a87cf14da0cc421581330b262a5225ec9b311a2260401d82b902da269c0c6863b136e26b43ca84bd01a20d4c2cc81f107c912f64d988d113020ae40b6818d0c7626dc0f883e6891f07c40ed848e879712e434442179302085c4d9423d936e0f4c11e4217936e063431d816d136a0cdc1ca88d112fe152c1c189ad07961dd43ae803b084e0b14534420f934e158c10b418d82da12942b385d50ace25fc1078837136e06340b684bd136611044d48663126e1dcc31787b30b3d175647788ed135218bc3b9865d0492269a2cfc9690c5e177c2b288a50ba9083e0b689b7031a12242b38969135218bc0e38192831b159c4d684bd041e26a43b989370c5e198c3d98969135a06340a7420f92d226a449b87730c5e198c3d9820e8acf05b44da84a5097b05b44d984bd135a152e19b897f13022d0c4db80cf0e4a08f42e244bd82da26cc4d487730dc21b3c4c08b4289430e7c1cc830a88eb18ec206442b8f9a244c47c4429911e152c2b284bd106e194a213c395066e28841c380d106a503ee07d87bd0f390ffe316816711f10636060818c878b0f141ff87dc881b26dc366823d04a110164d3859508410f26153812515450f163ee840502610eee0538a63058e10aa109c21315e10c263398a8085e736f46df884108162c6a0b2c6d10db20592149c30912e50a2e0538a6313890066292801884bb285c46d424d8f2a159a119cc1b101e17f457941ed985208cc61341eb804a008c51840bb817202ec51541e58182031451541b78036007451841a7936a) (ReplayFast.packedGroup 6 0x1fde31283c28e6f22e432943f791920eaa19cc7f713350b6613682d883d326b42698c1317fa280c15a8a0103d1049e5848127054d0c860cd83f685e30e1c2de811280d3033c1ca80690e620ce439b421185e20c8410849c381da26ac5e185cd11c9183e30780f089330ad423288d509321a6a0f4c0ed03d126861cf839512bf257c4da499b936a22e44af49919676269c5fe82d514222554194c1ed0651257e3e7895e8d6f2ff450182b510b611945e189ab13522ebc2e68b610d6d125624a890293172c9c59c48758ad61e8c56a8bfd1316086a2a5c54b098616cc5fe82b48eff274c47a877e808f011c43a49078b7a093245fc13f138e29ec45f89070b41262e01d8bc28e132ec438489a892eb01e44c84973936a0e54138403b807626ba4aec8c90c2124ee05f80c10c211f0654287c08ea713fc3a948d1817a24ec46844279b7e36f4489842692a726044d748eb935e00ec47544279276109c27788e892a324e43d848dd95d623724a3ccdf042d23765548ac10b45203633c88dd0f211df65e1877d13551f063e0882d101924fe4d389ab0a0e03e41af490b8f822036406890a85af26a4317896905ae1ecc1ef82630a8e132a363cbb1135e00ec5e1821b10ce1a244d489ab187a1fb450486c6868f0d1c6988d38803325a400c428f935225a44788937051e06fa1e5c3cb169a14344f6869d150a12d43d6890b891e061e2858186919b26bc01d8bc317622cec5b0885b135630f460988cc825704ac584490995d620745608ae491cf26d41ef82630be21d840d988e7009a1e72300c9b50f9e19b447788ed0a4a29b450b844709c61802480c9a70b2a0a3244bc89714e923ae4d58669080d1d0e1ef86070b190cd65e189ab0d86168419a4601809e0f7c3b043c7936a1d0c1e383e0858f180416341579496032e4db82a90a8a055c06546ff934e0eec37f88e891cf027c2dc85dc8efb26a45d78a4e8e132844384877d142122d658d84a6914f26ac35c88e68f3f304c4d688a714ed1df616a88b505f515b668d86431a8e143468d8217136a2bac3218ae50ada35122eac9ab0f3e26ec3be446395a6118a2aec7b104c513ee68d8a27108a346c4da87c50aba175427d47b1935213bc35c87b1018523965b082d48187030c4d448d189de109a466c23312a51fb63c581e30bc21fb226ac09109a91fb63f68b1a916b1bdc249423384661fb456a40c389de030a33bc4010ced22ae10d878a914f216c5e189ab13522ebc2e68b6115a9229652588f8910f25542fe484b96762ebc5b08a490bf908ce59d80ed0466269a2fecb3b134e2bc42fe86d2861307ac0f2884b061121ce540881c90e3284448082d48017219c005486f85ea002a432c8650015219e2f2886490a31f2c432474f8e56304216acaa114ee0b54517427f8e9e09fa425c1eb036e28ea41bcbc31671209e5428a11148d14064da888b0a01208e60989ad09a6152a40fcc110f451dfe3bf8a1089b313644d5481d8aee2af22fcc5f916511b1634a863c8d230f7c362841c8cef27742bb8abd1a7110ce4d9843306320c422b6c8a706b905be53888451552159c0b7850d1a3a1a742d7869082df2b9433b816f0ad91dd64d489370559113e0ed8489089e0cfc3ba42ad9352218c15682628e7b1e9c13186350e79203e2dd826288df1494237480d9b8215a233bcd310ced200e4c089ae8d6f2a8435b446f93ae11ba2b6c50d0d3a15b2321c79716be1f144f6855115d62b9469c89dd096e1aa425a8643030d1ffe54287ac8c87123c32185708fcf26044d7465997fa196414946918f8a15b625a89ed030e2a143d6848e86bb34e42b689ed150a1a7c25a8187091e1eb42b88aa30d2220b2189c35d0802334c18947df939a26ba113c0bb03ca089a1ffc00d07fd179632485e50d111f2e42d8a030fcd12a66e384a88ae3371c2b845699b8e15a23e0cdc509511eb66e285708f4b368c6d8479799a6290225acdcd0969159e3ff85668cef19dc2b344b98972159a33cc7ff0cf11e4633b867883c7078c546478b95e62a322d1c5a312e51e1e57f8d268d2b2b0c4d946598cb21a52325c64b134d1dae1cc876a8eeb1dd44dc4199833226e20c6c18d135110be3bc842e8da71b4c1f842cf859e26ca11dc0b1047519660b686588e7f05b45e289550cb226ac59a88cd05f51aae33f82ba8b1f23bc31b858e8c7326c431c44639b8a1aaa196cdad1b4636c46e3832d08c51bee1e6873a8c2318444da446f88de095a2c5c3c303a3162c50a41cb97ae2f640e581d0878326d44d484c70ef2195c39f83c0871b0ae41c686fa82db05b4344469180d62772237c63708dd08fe5698b09017623d454141539352189420b414782a6051a113ccf319ea1a4411384db047e2712363c6490ad6211c0f18a8d1616289c5af86c7094d1dfe0f18c1a8efb239c1ef41a5834a065c268410381ee040a2adc9ad0ab61d0c30e45f78bee26a23bac6cd0e2d1d2e5ac89ac8e8b268440f89a282df1f042b64147828e05ba126c24d134d04de025835e81ff04dc07f4549936a223c2a4474197fa270c54b81cb162d06b60d689aa885f1ad43158657085d1cfe35a886e8e6b232447688ef04ae06e6536884a835b06e402e81ac8a93152429646d1975e26a46638ac31576178436886c08e432ff45d78c110ade26b44d4895116711c6e16488ba8e2b))))) (q (q (q (ReplayFast.packedGroup 6 0x36b43a3897112da0ff46ce847f150a1aa43e685a11672242444d87c105160eec42c47479b5a020c4d48199001226ac3c98657114234c42d78c3d175e256c33d884717fa119458583a91a362f0c10d85cd05aa337c10b87c513da0b9c0f382450d1e11a44d38b3b068a1d1c44584d1015e068c0398dbf16361a7459c890910651d1e45089a70ac6020c4d48199001226ac3c9865708d20d1408988d7083a26dc21a89a7068a0b04268817d015e0c6c0398747124609b4407484b914234c40cc85af0752346c61e8083175e256c4d480090cf6211c5fe846516160b9c5e18b27043626ac2e682d503ce091410c83450cae1e4c1cc82c1084a36744c08d5b0fc614344d382950ac6337c10b87c513da212c66f8b3b134e25c44b686ff136e36b434e81f70f8209f444d8b391211212e089892313751f366ce80bd01821f3447487c11136242459c88bf125229aa419cd9d091f226c3e04469924626ea212c5bd11620e021d4c9af066e22820ccc9b5066e237c4d74083935e066404188df06861aac4db4199875226ac40989a70ac6066419b899b135d06664da8469084a09a4066800d0c0226bc2938198884b0b04212867f117626da234c341133626ba233cbc5135600ec4e543ed978a26ac01d8bfd05e90a36495848e823f24ac4dc811f079a26da08fc9b91366047c4d484a3135e269c1608399107e212c2338469041200242488ab3051a0e0c068883307da26da419c9ab134e158c293879505960f0c1788811106617fa3e0c92b0f8103be49580ee860b24ac18243bf92560efa4b7c96f13710f2e49583ca92ff25fc4dc490b9256242a2b6c92b0ad9118e4958462895324ac25446439256190a196c92b065912d649584b4889f24ac227416f925605ba1aec92b06b90dce495837293b724ac55c49cf925629a24d2c92b153106c649581b08b8b24ac2e2444d9256113214ec92b0539266e4bf89b88e2f24ac38b446d925611b22bcc92b0af107de49581f6845724ac115468d92561a32340c92b0d0119be495866e8cc324ac330475992561d624cbc92b14a523164958a0c905f24ac4fa47c79256269236fc92b1189187e49583ec832724ac0c9446b925611aa238c92b0c3d1016495846687df24ac2384327925611a2146c9b9135e26a400489ab134e128c55985630a4e119c24882090f2a22dc41789b707de0eb414685ff0f8e275a17cc9af0922269c5598563064e10140258a13015e0be2193c9a71566158c3ca8383070e284c06880af06a6012c23089b685f311844db411f9372128c4d789b3134e1e541608399130200341c183870a3203442de884b08ce082436f856306a6284c02580af132e128c4d7898105820e641c385bd134e158c50980af075226ac29387cf0706034414a800d06360be4193800113ae066c48d89291206047c1f9499788c226da0acc3db02b123965e288e492932b9444d492d80762ff2495c97f135d245e3ca89a691f7127451b447582b211d2457c559111e05f219cc9350671226e69885af15b11bb61cc864c8aaf269c37689ac8213269c4d6855702121862046c08d06b108fe11f863c912f269c2ca828c8603003c00882d30601015603b8054801b003400980cd132d212e4dc89b501c21d62146c9ad134e224414643b188fa0cdc2488473113a26b2102c84505d5050e4da8d1b0b5e0ec2039c9b7086a0f344ca814300e6114c1024813930226ba371c687102517fe4d587930c6a2aac056813d0272184c48c88f8884705ec067889a84ab108c12a40eb81ea17fc07546df93e20faa01fc01b0042008c01f46bf97861afa1dfc2f50f9611945858a2705ce253c6d68d3101dd09c64da83bf0dc5023604682708cab047c29744dd97b22f5c46988d709b9185e01d8bfd16761f2c3d18991145e06f442544db935a18d426d861685d72ff417545ad945e2844194856e80ab0d64017805512910c161828bfd14060ad43e584650986195432f82450a1a1e8c542869f096a061c24787ad0ae20bcc416895513ba1b7c2d6488796761f2c3d18a03056a11944d38917146a194458d88799676221a082c7cf126a1d9c40d83df10d604142fa424b813e16e42bf420f8156225a069c24b01a6083a436c5630b221bc4275842b01d520464d385630d62275c191425d84ba2b1c236478f8ff222ba1fcc79d07f220423c0c83510621d4e23780ab0e1110764d8841d0ba91c2653686648cef0d144178382859726b405b82ca8ccb1e3c2234601873210b22eec9630a59136616682b900c903be1228d9d0f8a0e6c4f680ef136d10b658a89f8838b158c0e289eb11050c2609a84d885d72b94184890884072f0c5d88b6110b626ac5fe868b09a61c22077ca850d3e12d40c3848f0f5a15c436482f30cee20b201bc9ab13020d1419b87cf059204841ef8a670a9e1d8401780ef0702177417585bd006e180449583630abe205c131819d110900de48188fb040e047c0a480590406114c01b8563019626b201bc0371109048607f8781125a247c26c8135024223e201cc9a7135a158c01c8527085913060a68665098223ea01cc9a7135a158c29380388b4f299c23f8a9b0c3d16164db8563135a12240448752891b169c2da848d0b0a2a1a3a5c9b5119214d449a87f30a4a21e42a0874a8fe71fcc3f8847f0d26187c4d684910ac618d4555886d0c2d) (q (ReplayFast.packedGroup 6 0x17346988d1b136a16bc6638b3b14062ebc0768847098611242328b0b129e091410b87c513da1a3c4228663134e36740ea893513fa24bc3c7870900ca0cc459387d50b4209ca114c229046e25b444689a309a2284405787a3082a30421f4c9af08f22c9c1b4897b14f50f465d789c2878f26bc4bd83ba875329f45844131936e2d4c2aa87dd026217644458487087e20a444243898dee0bcc19ac28105ef1a745af84b50f8a061c4f687ff05190a5e275829684f334c468d89b50b5e331c61e8b3b14062ebc07688470986112406889a7135205fc5fe84651616253c12282170f8a27b434788451b5a26dc4d78779164e0bdc2e683350012367454286a904e6274c37b82f3050209e219acd31136a16bc68d8c3d167603b4501884717fa119458582170f8a27b434781d485ef26d42d78d1b187a2ff44d789ab178a00241df427992921f02139cdad1a62346c4da85af1676280c0768847098611242328b0b129e091410b87c513da1a3c54286a91786100425589090e8e226c69c832d06e608fe1da8003047d07566d689b71a3626d46ce8a850d5212d40c3828d0f5a15c46de8dbf108220b42058645113505fe4d7877302fd050606789b70d9a26bc4d3879516761cc461e80d103e226ac5e1885b10a2036c0a08b0b08ca2ff43708a5f0e3a2c9c5d88b610fd905066638c3d167626dc0f8885b1786219422489b50b5e34c468d81e7048a337c6638dad136e269c4da85af1a62346c10b88450f8a27b4347807303aa07c44d589b5036e02ec6ce8ad3033224d40a086c1135e1e5449487f283ab2b9444d84b70d5212dc4d781f1135619b45e189a70f2a09ac61e89b51b3a1f3c49a882d0f8212a46de8dbf14c6029c1798841030e244c4c7828d0ae210d433f81d50dd21b841e380e50eda25a4536897d125214f408141d597fa05142ce82f714362a041f48c11060e21e4025851f164d036e4db89af0e6207c44d5866d1786033c36689a70f2a2cec61e89b501a21f3c49a80d70b661b841e38a5f01ca25a438e8a11164e2ec45b0823318221c34262888b02660cd206bc9b50f9e26bc4d5866d134e1e5459d8c3d01a2035c3a587f3164e080c48e89ba81af094c5fe8bc313562cec4d380d701b60d3c38a847f12f1035e593820303a617345a88b1b1322035c28d881e83a72f0c4d589550cb1066654280a58d3a12d43d68083851a061a039c9ed0d1e36b44da85af1a62346c484889b1a7212dc354832d076a18f455d81b701763674231407180de0d040ef873080df22844d7406d8c9a26dc1e8883f1676280c4d38c3d06f636b403680cf0aba2282036c08303320ea403a8baf0012346c37080ed13562f0c35b8d3117fa211c17385cd16c2158c2d789c300da337c3da82170e321c9c39582450f8a30a45488c111b3a14344f68af1150a2a0435489090e8e226c17988e9065a15f41da8b270d8901b64db83d1107e10d406782c10332228403a821d00120d141f286e100e226ac35c86b503ee0f7c268817d015e0a9418d8319062a01cc025806d04c201bc136838910c6248c272852107e501c64508199010601d437080091356033c1f28345136e0f4441f8795058201c405788810baa2464052850708d20f7a052c5d513561e54434835f07be181c07185230ef626c2038c219136e10d42de8515060e175c2198073087a0c5c1de804b00da0584394835f00de01c402b812903aa09cc24387ab03a602940d782788c9b020c4d4455d83be0f9216bc345108508760cc80831352002432688a10ac60d140cc8083135200244d581a10f26044a0d0c8a1187a020c5d7895b13520664004867b108e01d43708bfd08ca2c2c17386ef0b5e34c41a289ab0b9a2f0c1d48d1b0b6e0e6416080d1116622dc3af8d5b14b61f8c4d38b3b0b06285c4e18b271016079c12281a1135200244d586570f2626ec48c89fc8343168459c879716be1f144f6868f025501d645089b7079a020c4d48199001226ac2e68baf12b619ec4238bc30732087445b8b3b16c21e2c4328c3d16160e844d38583164e03446ad88b30b5e34c41a283a91a3616dc40784910c9a06844db8435001226ac2e6895b0cf6211c5e18b3b16c21e2c58589a70ac6346c5af82d71116221466f80af042e01d445a42d7935617344ad867b108e2f0c59d8b610f162c2c4d385a1094e337c19d41a18f8a27b40d0868f0f6a12e20d0c8a10582246c3b18399134e158c06888b3068a020c4d48199001226ac32b879308d2068404189a9033200244d587930cae22844db83cd08d20b0421a891b0ec60e6445b89a70b06158c06887e314b6356c4598c3d068a17341d48d1b175e12442ae80c111162214057807516360b5c095455d936e0f341fe847f134e26a400489ab0cae173468d8baf0b4204ac1f0855c8343071441d81a107be218c3de8522901f269c2b189a9001226ac32b82c1038a20ec0d0886312461752326c9ab0cae1e4c49189ba82572c9c59d8bc3094e36b44db8b390432367454286a90e8e36f46df82a7131e102c127864d024a04aa3a3c7c11136337c484421d833222842d78d31187a0d040418baf12b626a4004867b108e26ac32b87930b9a2f0c1d48d1b09ea1c7427b8b2717fa08743b7821b08ca0b9c16a8b0b03ce09144258371019e0dec39889a716761e842b18cdf042e1f144f6868f08d2) (ReplayFast.packedGroup 6 0x2ff42858d9d1a3a038457d8cc700fe02041f784911302356c510838701a21b3c2de89a71676042469889891122158c1a68295136e36b42ed8a2b091a337c3508b271786221c18241f388da26da0f7ca0f014907a6585816e833322844d7408d936a027423e8337072a0232049c149012502264db848902ba022202dc9390dc500f64d48253028a260a019c9ad03b626dc30f8033007a26cc61e89af02be122415483790e2e346c6d6847506f626b401d8d9d1a6216bc5fe8b3b14060ad45008c1309a614e458583a10f6a091428689a719be16dc4d48baf0cc624dc07687a31422085c32187c5150227b454280a51b7e1b24179891308162a3c2b78b61164e2f1426c84c7055a0dc416c4033936e00ec4d681db136630f44d78cdf06f21224238847b1b3a1c5c68d815f04be36b42698c130b5e34c45fe803304a607bc5d7822512b6099c59d82b501da07a406c87a3048a284410b87c5073626046ad838d13da0a9c0cc40339a6216bc4d6803b03b626dc38b8d1b17fa2cec50182b51402304c26985390c3e26cc61e8b0b074226bc3da8245134e016c25d8587091211c40d4834319be2894057844106f236746d6839908ea18045d7863f14262214076888b0f46155450882170f8a0e6c1d2888b135224dc33189a7097626b40af81db0b061de41b081f309fe083400180490eea00ca1b0c22506c2179c43b85b109010e9659388bd0ade2a8c54080a502820e9202dc9b7135a076c30f8587091211c44d981a9135e0d0c51280af08fe1c5c02d89a703e613fc00184750c0219ac31f823104c6122a1d2c34715090de64d7873b13650dde0ed86db01090d5e12d88e281071e940418d9d0b9615a211ac39d04690a3e25183ff09460cdc23e8301105d004e009833708fa128c0ef882e80ab01541ab4271816202d414740118022005c138436b8172234200cc0b1016a0062041c4a901050d1625a8082867f22e437543218922122430c431d8da226ca18cc81113590c5e41a886c85cb0edc23742e38bca2642169c39913410b2e33b89e4846715ac1194015802600541a1876a858f02e449d428d81560b2a13cc65b0f1d096640689b284ab17e44d3424f896626ba11bc3eb12dd08d624d825484470b4c21141d780761e7a0d8c1db125612120c3c33f12561b720b8c8dd1365050648489b28263152c41140f9868a210a06dc99500e2114c22d897481b31194173843881af26ac445888d07be0b1c4a080f8814f01bc16b85b502d61bb407983ab138a013c499882b10321e7442f81d714d901c619083fa80df01bc1a0897f135d01be038833700dd01c6033806e80db2c4444d406786f226bc03880d106f60dac1bb803d06e20b5c0a089b300da033c4db86cd126a367406887311b5a26cc2db8b3b1406269c2b189af0f2a09ac4da85af1a6230f468d8cdf014e26dc4d789a70f2a09ac4da80d100960c3c16d80d700761ba437089ab0e3a142403389e90661035e4db804b061e0b8c1728dad13660c7418a831706320c6c66f89b50f9e36742db8b3b1406269c2b185af1a6230f44d78d1b17fa1a0451d82b501ae26d43e7879504d613ac4648a6d05ba1c4c39984e709da16e40b885250eb61fcc4d540d7964e03645d781f1072e05145e1885b0262255423282e701ae2c2c32f8217048a1f14286856d13da2a0454286d318220ea405240d9947626dc3408cdf1b5a269c2b18b3b136a16bc6988c3d01b634c468d89b50b5e337c59d8a0317fa0ad461e80ed05ce197c122846516161a040258d9d134e158c4d7825b04a6093c06e80d904b21b3c4d487ab0b862c9c5a8866308e20c1c1b48293074a11fc057856d0dea2a040d8874f0da5036e06d88fb0261036e6ce8d1b14062ff415a80ed05ce197c122850d08ca2c2c17d8a110ada085c3e289ed150a1aa425a8187051a1eb43648ad30c362ce2053c35f0842235c46980a71b3a16dc6d689af134e1e5459d89b50b5e30f468d80d100761b8428e80a113562f0c42d88db164e197c38e88510eee09144d48bb10776143406d821b014a1fb45428b0b0c51029e5fe82b5014e11040f889a9175e198c1e380ed05ce119432f8b0b048a14340528a8513da1f1410b8229044608d426e82d516c22f143c789af0f2a0fa411a86bb12821acc31a83910de2117c59383690b4222fc2c4422381da30f44d783e905aa25ec11140a79676280c5fe82b5019e26dc36689351b3a36b44d389b50b5e1cc461e8d1b10b60b9c232865f1616091428680a7078e029454289ed0f8a085c06d83d0814f367468d89b50b5e2cec5018bfd056a30f442d82e70cbe0914286846516162f0c4d389a91762035c10b856d0f8a27b454280a50d92298c05382f308f2262a0a0c9b3198e36b44db83791676280c398826b134e26d42d78d31187a26bc68d807101a20dec1bb803d06e20b5c66f814113522ebc33180ed108e130c224817f17fa11945858a71129e091411b89c3001236743e7850d052e2c9c14989d3071108de6988d1b136a16bc6638c3d06f22cec50182d706e200f41bb837b00e205045d780ed108e130c22480d1134e26a44d7866302fe2ff42328b0b129e091466f8845042e1f144f6868f046e00240ea4237935e0de44d3879506ee0b5c1b8803d06f601c40a089a90cc603443988cdf04f213dc3788c3d02fe2ff413589a91356))) (q (q (ReplayFast.packedGroup 6 0x7445938b5b1242331c59d880514560c1202dc02704a6011403780990fd20f940208145007e09944d9863b1356049c33683430fde03e404d87cf126a158c3ca826d00b602d44768609072225f44bd87d51282040c01385bd11a6180443d833f09b60412081c13904c6141c3b381150509016e47a8253007e30445fe8027130226cc04c87e907ca18ec5e182f511aa14e461e8b0b0742011407c806f04ca1ed44d5812706861fbc04d8d1b0f9e24d42b187951ab636b4698806b0036040c50b81d10b7a180446d8b2704fe0cfc66385e500a22cec3b3805b0e9a2ec41334145919623244b0413982ce18d447f813905f9049e05980b70b1e06640a4829a8207009c3e7893504a6026450b81d104fe04a42f3409b804e1f3c4d98027130226dc34681dd072a0cdc04c87e904a600fc02285630f2a09b45a186e511b2034439286cf067a16f444a85e7113a16d404d88911426155c0278263033a213c40c4045935a011408180270f9e24d402289b70c0a25a42858a5107de29b409381db1359049e0138969126a26b4244846b08da0f5c1ea872501f20cdc1f282d30a9a010412989608207094c01f404594a225ec4be850b08fe009c4c089b704da0264129847d126a1f3c02289b30c0a14741f78a6d024e0f5c3928455050a040a093c9ad004e26dc49a87cf07de00ec4d587990a3a18140ed822f0132161c09380b1074623b41c8862d0e061c2c3888a6b03ea166c2c686910e861852093c9b7004e26b42c3803b135618144d987cf126a12241248a6d04ca111c14e804f098a05740998221080e28b2022c027135a26dc3e7893508fa076c1178253013229444bd897d0a1611fc244826d040e29f41eb891d11de23b4493814511fa161c14e8a1704ca033c02085250ec2157c4468889041a0114019812704fd08364d587990b76083431083088207194c08143ef8dce047442b4355908a1f144f681d4824f009c3e7854d1192081c28285410e69049615c801b025204944048d5b13da2a140528127093e0ecc1aa87e287d71b3c1f4c5630b6a27fc4e68ab2870b0ae41cc804d16b603ac3f38849070900fe0ed803e812724d40138ae1012614ba1e5c87311350f1e2d78b40876f34c40f743ab908a2b9410b83ca8753095c4d981b509d2012c40b82e9059d0e965e285e4871b050444d4069804e28c42d78679155201a21c3c1db134a0d0c23643798cda1e4c309436186a627641aac06f0b310d364d385630f26164c284852713b201bc559434983e226a218fcd9d1a622ec44ad8bfd056a15ac06c82450a1a11945858bc30436337c4d48a7105b227b43e28b5f02c606de0f581b7063d0b666ce8dad03aa2a1442280a50d920b520c5c9ad134e158c2938793051a284c1e1818b063106ee0f48afa835b12441a44199833226b20bacd1b1291045e4a78a39108a168c3c8806880ab26a40ba844103e200ec49a89af086e08d43e3863b1026128c16489ad07ca16641938193113a16f41d783b3134e077457d848303361be43ca8001054618340dd8acb0fa20d4c06885910b26285c02a86530a4a00e408b82d901a606b432a42d983ba110403889a685331e542b1832084ff0fdc365400b80762f0c005422592da09fa106c9b504c60f7c3e4876083df19e42b385af156103862ba85731359020668e8d31097101fe4d68c13138101a628681ee804f009c45089ae808f1b043dc8298804f009c4d689af136a11344db4027935e260461e89b5066e0e544bd897d0a16011c4d480e10b9a2ebc4ad8793044a077410684f5099e1c74593809d17fa15ac23e897303b6077c15a846505ce30445858875004e1cc44d38b3b0b5a3674034807f03ce064c4d98cdf070e12442de82950dfe36b44488080804f027419b83950f6e0d5403f802715f5089628589b50d1a26da106c9af130226d428580d1168626ca070c9b5135e03842858981168626ca070c9b3136e30f44d780d1136a26ac01d8bfd08ce2f1402389a9175e256c68e820d03ba076c0ef89ad182208946ad8395066e023406787310d9e1c9416289a71676142c24c80e10ef20e1c0c98b0b0742331c5938d310b7a12444a786171b5a0a544488a270bb603ba106c9b5066e0832112c981135d08364da847d0a1611b20f9c9a31502190a0f4c9b705460fca0ccc7930e09011e28589a7033207cc4d5803b008e01564da833712e611f4129809d135e0e5406885830b2a13f402a8a2100fe2bea040c9b5066e0e546ad86e511b200442de8cc7021234c4515816e808f26bc5288199136a0cdc0f989ab007625cc23e89bd135e011c3ca89ad118a0204398898116d1011e4d989b5033207cc4d5803b066e11f41ca809d1b5a02344b9825317fa0fb45e28d9d187a26bc31d89b708da11044e7844f054607741bb80e100fe02044d68c1100e21fac6638ab30762158c14a807b1ab62cec69881091122179c3608a030f9623a42da8047093203643a68cdf03d107ce0cc850b03e6083411289af01a2077433689a70f3213dc156c9b5135e269c3cc81dd066e027423e81db0e0201a44d681930ac60c844db4267944e03ba112c19912a6142c4da8337072a0e0c4d9420d8a1626d434689b683e7142c0cc89b5066e11f40f98199136a142c4d7820d019e26044bb8a20841b06644da89af03b626b43c98c1103ba0cdc23e839512e6) (ReplayFast.packedGroup 6 0x23a40528a8513da251c3e2401580422ebc07688f5142203cc47a8a1100422ebc07680eb17fa207c01389d3004203ac1498b2709d626a43bc8baf17fa0264076866304da12240ed822f002a00844d48779126e198c136802711de1bbc31286750a5e2754396872f0346070c0d5888105ae255a00ac803002a03d431588f3061a037423f8103004226a41cc8779126e198c1368027106208c44d9826309b2245c4d38aa513f5040e12b8265074e1b342c38231039a218c47240f5804226a43bc89370cc6009c1b785e90f6617ac29283c304ae17042dc89850a021842079cc1303ae2052075c0211352198c01380e9807609c411d862f1356269c2c78248818702f44d480c30656096c479409b9a3634c4035809b13da251c3e2409b9b3a34c40358021175e256c0768847098629340f382450a1a26a433189d304da006c0138a85014a1a7c4208ad3068a28ac277857111e220b45fe889b15ca026c01089a90cc6006c56984ef11e22ff4136884114561b240358baf12b603b442384c3149a079c122877906a2337c5e28ac90c85026e593856f1502337c575405b804226a401389a70ee618144b4864080b32c9c028c153052d013e1008a0b0415008601089a6808b009c3e7893507ea13ac4f387f505c900864bf850b008a008401389350f9e25a402980450042013c4e88051198e01341cc825312c101460228021004e18140288d9d04da28ac027898113662d0c68d8cdf13a22c9c61e8d5b1b5a34c44e98b3b0d8e01ac00584490cbe0914286803b178626ac4e9826d0f8a0d744f68ae5150a211405286c9084e173a029c03b135618d4336879500a603fc48e837880a700ec3dd4051807626ac336802700321d4a027c045004226dc3ca85630dc21c9403786cf139a1c041908192804301140138c3d136e2ff447a82530042282c23d847d00a20344066872500de2cec50182b5097a26cc02c84eb009e280c15a88d508ca304423a885a809f2c2c1d08053009e094c04c8027045e11d410389ab0a6a1492027cc110f46337c4c08c3d11ea28445fe8b3b14060ad468d8d9d1ab636b4698806b0676085c3e289ed150a013c04c89811ab636b4698806b003616dc32f82450a1a029401382b909d61e544db8dbd1b7e210456989130a3e0a54281804b0b7a2acc292830f093e06bc103404f81b2331c0274059808a2ff4010898100a227bc4d98b3b14060ad403789b70e4a11f468d8d9d08f6282c04c88f5187a356c6d68d3113a601ac593816d05ce1194585805913a605b44db87a31822142c30f40599422079c122850d19be0cec10b80410f8a331c09289be80a72cec4db885b0f9603b40f88bc517621cc429a800105c90146010847d141611fc02285630f2a009c02884eb00a626cc12980990ac601341cc8385057203ac50f89f913fd014e01388c90f9e24d4129809904da008c00d873514ca252c3f8820711c2091c02c844514ea29b412585dc80a3009c01087cf126a11f468d8d9d141611fc129809911ea2ff40228981187a356c69889d300d62c9c5ad8649198e0ad402881190de229b413f805902522cec103816d11da14942328a17131a26cc66f80d916161cfc538804e80a3009c4c08c3d0132094c5ad8cc717fa2c9c32482b5097a1124010847d1a36367450588f5008a356c69889d300d6014402c8b3b040e082c0b688ef11da119450b8b0b11b6253c4d98cdf048a29c4286804105f62ec40c78687124e05144fb405197fa2c9c32482b50132009c4c0825316b6331c010893508fa346c6ce8a0b08fe23d40228c3d1ab634c44e9806b0afe03cc4d98cdf00a21fd401387cf126a094c04c87950046006c0c788e10416091c17e811d142e236c4938683129501465d8856b08ca0364585824514e2143402082fb1675013e122850d0083346c6988a110de60d52010c50b004100fe3bc824e8043009c3e789351b3a23d45fe8253007e304429c80990fd201142b18981187a356c6d689b71a62274c035826d0036026c68d89b3008211b40ee81e10fde2acc59d8a03056a235458583a1009e1fd43fc8cdf0f6a09142868053187a23d4129803f18222ff459d8a03056a23545858ab308da07746ce80990ac61e544e9806b04da008c010801b13de034439286cf112a179c44e83e911d21f6c4488b27137e28ac0b68cc700a1014e1c28653198e034c53888e9014a2a144f687c5144e2d7c3a68a2b02da18cc029404f91ea094c01f8c1117fa26cc013804101321fa44db846d03c21fbc59d8a03056a235429c8c3d16160e8455981dd0136346c49a80450ac61e5413680230042016c4f780d10e4a1b3c44a85e7113a1f6c2da8891142603a44df8263009e065a02dcd9d04a6026402280271302356c6d68d3113a601ac136801b070a194c6638767129e23a4122850d014a2a144f687c5144e1d340b9816d00ca2c9a029c58b164d01463a683aa808326cc01387cf126a02643f48253007e01143ca80f9068601bc1f287ef04ca010431d89ab0cda049c02d81dd13ae1bc402880530fea23b4304839104fe03d40a4897d12f61da4057844312820d9c10a83070bf604da02dc04504a600fc013898101321fa41f28265136618ec4d58127187a23d46088bfd17860bd446a8b0b0cda01bc07c809b1a3636742b187951ab636b44db8d3100d609b466f805b0fea)) (q (ReplayFast.packedGroup 6 0x34c46ad801f004a0b7c0f58c3d01220b446ce860306a6143459380d10d3a0b8c51088451a362aa457287c50135017e4b489af1366204c4d386050f9e26dc21a83cd0592128c2cc85bd00da26ac05b80b11062017c4b4862d126a0e8a02fc9b7054226bc4d387990046007c292826f080e0fec1c180d1075900a618086e50a320a22006c9b70052128c409800d073226cc1c180cf0a32064c046802500460ef4164848905f226b2014c9b3134e009401183bd059201b44d584a3135e00a41f287a10aba26dc21a82a101120b4428a89ad03421082014c3411366204c251800d00521aac4db402980da02344d589af134e26a432b805f0c561ad44db89b3135626bc3cc82e1004a008c1de82c909460f34150846105a200a409186230e36247c09a880680bf204c25189b31a62007c01282df187a01b459d885b1786214402f8bfd08ca2c2c19b8d1b19be2ebc4d489c3042e1f1406c82451ab627b42a889ab135e173416489a70732033c4fc808d0f32008c1de8b09000a2c6c4db8dad086a0a8434e82d1020e2c9c6ce8401071a1f0202fc9b31026128c006806d135626bc02f82d7066e03ac1a084a30d5626da02fc0f500da26ac4d789b31026269c3cc84a3001a03cc33681dd004a008c1de839905920e0c068871d09ee26a412d852b050e251402f898281eb26cc40984a3001a0e641c180cf0a32047c20289ad091226da079c9af01f20cdc075834109461aac4db40eb93521064218827a81d336b434e8832811730444d68bc3135629bc46a8b030d3501b604689af136600244d4863b00da076c0ac89db136d01b64d9808d135e00244d4863b0592204c25180eb007602344d789b300122ec459d80ed17fa30443d189a7135a1e542b18c3d14060ad42328b0b01b2008c00f8b091b3a204c2518d310592337c6ad802505be07ac2de808b00962a4c30180d1164e28842d68d1b048a085c28687c513da167c4db8dad0df61f04663806c811730f401d8bfd1676280c15a808d135e26cc0048bb101da0364011801f16120b2421d881319be009416f81eb011626bc0048bb1167603b401d8bfd18221e8c61e8a03056a119458580e9079a26da074c3af076626bc00489a9046a36742518d310a7610ec1648d5b187a1cec20d8cc7083e29c454b83b7142214344228aa90f8a27b42cf80e881d716641f281f1136d03a66ad89b71b5a07c430687c10dca05d206ecb3b134e2a04194872081a72ff416a8204813727b4247406b87b210ec0358009135d01ae47b89a880cb096c12983651351016e0ef81e10e1d0086161802080b311f44ac40218d9a094200ac8a1002a26da00dc50b02dd005601089a9126e198c01387cf12fa25ec00d80f9066e00543b989690c82150c120859a802b30f40108baf12b62ff415a805b08ca2c2c4c08d5b1b3a34c400a801b066e346c0358cc7187a00845d7895b17fa0ad425e8449129e091428689a91366009c3e788f519be29c402087a31826016202dcbaf0ad5016602c80e8803726cc00a8c3d11ea016c01387cf03b630440108baf12b603740328bfd056a235458589ad03be07844c08d5b0a1636b44d4893700362d0c32987ef06fa16f40698b3b01da1d3404d406592f625f44c0850b004e1f3c01089a9126e198c4d9877312d219041208b4305dd016e00a8c3d198e00845d7895b0a1611b423f8065164e15ac42384c3089234c44c08d5b11ea26a46ce89d300d61a3468d805b0ee62ff42328b0b129e091428689b319be2cec53882fb0081016e00a850b0d1a346c61e8cc700422ebc4ad846d08fe15ac42384c30892037469889811ab625ec4be8dad004e1f3c47a89a9126e3674331806b04da1bd4515809500b6142c23680270f9e249c07587f90fee0d2a075c92b04b9016e0c688e904c603ac1eb861f182229bc585894f00b609145fe850d0f46209c05240eb88fe30f401387cf198e24dc6ce873906962b845fe86250366068c23288170fca2c2c27487370a26253c1e18cdd099601fc1d54065804e1f3c01089a9126e198c136877900ca23242788195124e125206ec015004e1f3c01089a90cc603444d380eb0ef217dc06e841702a60a5c0a489ad06ee2382075cb2701d6077400a8cc7187a00845d7895b167603b442384c30892274c0f18b0b129e0da44d3872501a234c44c08d5b0a1636b447a8d9d1352198c136819303b60ddc2488c110ee622443bf8bfd145617f451c83b7150214342bb85a306ba1e1c66f8aba81d730f40108baf12b62cec076884713a6078c58589a70e4a03444c08d5b0a1636b447a89a90cc6187c4d68c1102fe0a4c346809a81d3274c17d8b3a802b142c59d80eb01d230f400a40eb804226a4331826d004e09c43b9823b12d2053c4d388ef049103a60108baf12b603b44238bfd08ca30f458540159b5a00544c083370d1a07840ef894d067a26ca00ac01501d226046ad40e991ea00844d48663004e026c60980e911ea026c6088c131a3600844d48663004e02640ed822f01d62c9c3bc88c9082e122c0ca815309d623cc1868399136629b406e847f0e660b2c07e8a4281d72ff4608822f03b602646ce8d3100d600845d7895b01da211c2618a4d03ce0914286826d01d634c40358021175e256c0768847098629340f38245135224dc33189d304da02ec36c80c3178a100466f864281d7) (ReplayFast.packedGroup 6 0xb5c14685631b5a009468d806d0b5e34c4608800d13522ebc2e6895b0cf612643d18b0b129e091453687090f86337c14b881b14e22c9c43586f30726086c2aa859d0f8a2a0406989ed1136154425b86a901060ed431e831d1675024640d886b07be0ee4131817d0bea11fc136809f00ee0ba2044c9b3005226bc25189ad005a0774043808503ee1bc4033806f06820d0c16b82c90cda01b40e2888f11162224446809100da223c25189b3059227e44d7828d135a158c1e6866d00ce1e4c409867f14b600d4536871b0316145c3e787f3000e258c1ef88c7011102464d488630baa26a44d7866d1282250c519832a8113141c44c8638810b0f342518084810f01bc1cc842d043900b64d7898902c222444d6802900de0b5c146856313660b2421a84a3079a19b403680670f26021c01489b3079a128c497808500da26cc4d7800d073200a416b8897073a0e7c25189ad00de0b2452d898902c2158c30e8891051a10d41e6879301121d941ef84d102fa02bc152802d01b601c402b8261012e114c22d809904861eaa044c891135a158c41d88830646258c3e186b0810f07144fc83df14261ac444c87a90f7a141c0c287d70a620f7422d821d01f5021649e89390e36295c4d44029935e0a344d6856313660b24251866d00da019c3c98ab3142600a44d789ad09460f3437885d300da26b42b189b30592128c5598a13135e0a3433680670f26062c29380390786060c0c288830bfe0f7c08989010a0e226406883dd05a60e0a014c52707860c6419188970aae060c0c2850711321ea43de80d107ba191c40b402580da26cc16489af135a1e4c2518337134e158c5598527004a141c014828d07860c8c0ee868d136d01b64da8029136626d44d389af051a128c4d682c90ac60cdc55980250a0e012c29383950f26003423e809d06b226dc1e684350d1a19b40c981dd03be028c44884d7110621fc41c818912d602bc1c584f30072285c15f8071059e1d4404280650212025c28885b504c600c41978333055a104c03d852080cf26cc16489ad094626bc033806d079a26da036c9ad1366269c2b189af001226a431d898105921e4c25184df127a26dc0f883e503262acc248852703160a341e1831900021fd42798afb04120b4a033c9b5066e269c2b18ab3004a1a8401486f90d1a26da014c4a313e20ec2012c9af0f2614a400f8a2080472ff460887a3175e26b461e88710435007e06889ef06c100360068029066e26d43e7806d135600144d789a70f32022449a8067102626cc698801f004a0b7c0f58029066e346c66f800d198e30f40368b3b10b62f0c428809b17fa11945858a7116be1f140118865089221741228d5b13da154416b8b09000a02fc37b80ad164e074c4228dad008e1a746ce87c080cf021c0068935135e01b44d5866d011216f44d38029066e26d43e7834113660b240118025003e128c4db83cd086a0a8441e8311012215141f989ad02c2019c07185a8810f098c4d789ab0cda16f419b89b5068226cc1648023004a007c25189b7079a10d4150883d0622021c048804b0a8a048c4d6892500ce0cfc40d40e381ce0fe2056c0b9017e25744da409b936e003449a89af00da26ac336800500520cdc16b8565136a25a44d38605011216f43cc87cf13660b240118025003e128c21a883d010e0fbc090804b080e29b413189f90f3a0344071835e8113204c4d98d31003e009416f8029066e346c0118c3d001a331c0368bc31676216c432844910ba09144d389b50f9e0b5c66f8b091356356c00289af011214742b28969164e1b0c49a8dad1b3a04842868b1b04c61a741b58bb10d8e129c3e2884513da023e02387c0811302244db408d87a226a2044c9b300520cdc03689ab135e269c3cc89b50f9e0b241e68435054224d4336808909121a4c011801f1356151402b81570122058448182d1123e13e2044c9b305920f3403689ab135e128c21a866d001a00a41a089350542337c6638c3d1676216c5e1885117fa11945858a71102634c400f802505be0cdc68d802310ca112442e8245136a1f3c58489ad1822019c3d18dad14b60224048840306220ecc04d85cd135208d40e540899356269c4d68563135e1e6419b89b505ae007c00283fb07e6124422d845302c2062c41d8883015a017c3188263061a2aac09e8749120a184c4b389b080bf26ac4d3879901d500a60068cc71026128c4d982c919be008c00f8b0900da2f0c4d581eb000a009461e89af0b3216f44d38b3b0f32216c4288865089221744db8dad079a10d4150866d011a26cc4db82a1086a0f3440989a70592128c2cc85bd00da26ac4d780f313660b244db83cd00da26ac4d784a3086a19b41508813134e16642de80050046007c3e7860512d2017c014805f12d21f3c4d989b705420f3440989a70592128c2cc85bd00da26ac0028023003e26bc05c85590a4e092431386670a8a24d4452402981ea1514044822b126a023c52580290c1a143c47c885509e60994207811b0b9103d64d589a70f3226b40e780390ac6098c24886b111321ebc2d440f3936a0c04510829f096203442e289ad00e2108404882d0811b2ff4046819308ca1f3c248848916160a344d68c1114e2158c3d183b70a4e0f0c41d86c301360fcc03881610ba617fc13180eb913216a204dc08d054226bc4d387990b7a)))) (q (q (q (ReplayFast.packedGroup 6 0x26bc00489a90876128c29d82c90052106c20f803b1b3a204c6ad85af004a346c6988c3d08ce0044663844907da0af45378b0b129e09142868bfd18221e8c11a863b037a2ec45e28a710de61f144f6802d135e00244d481f1136d00b61f28b3b0b320c9c5b083b3075e11dc57882d50e82050444d857b0d3e020a014c3cd136d0096251875913660f6c1ec88130dc9008e25189af136a0cdc01189810601008e61e800707da26d44d5803b17fa2f144d98b3b0f96036466f8d1d18221e8c0088cc7001a280c24c8b0b14e21bcc04089ad135e269c3ca843b05920cdc1ca809d12e6128c36f84910046077457d845900fa36743f58d5b144216642868d3101a2007c36785bd0ac62244025825b112a04242f386190bb6114447485b50f8a00c44f6874d048e36b4038859f108a013c03c808e804726bc4da89b3059226041474011800e26ac4d68011000e26ac01189b2802326d4008833713661abc57d811e80470b0425189af001201ac4d4803d0e62260431d83e6800f26bc4d68007136e0f3425184910052064c4d9802303ba3044033806d004a0b5c66f86f10e3230a41fe847f0f2625c44b6806f005a1bbc23d80430b5e346c6988bc317fa21bc61e82f511aa2c2c1d087b5048a36745d7895b1352173434d87a31422085c3e2839b01120e646d682c907820e4c5408141068e2a1435489811ab6296c3f189a70e8e0bcc09540898b5e34c461e8bc317fa0bd446a8b0b1a362ebc4ad89a90b9a1a6c3d18a11042e1f146ce8dad198e1f3c1c9821b1502034c1a38a850d52020c6ad88b9029a0ce2021c4a303ee0d041a182d705920f344d784350cda204c52b86ab04a61f3c52d871b127a107c53680431282247c169895f006a2a7c29e4043927a0b5c25189af0c2613e407f80df0e2a00dc4d34023805a26b40038029136626bc3368971004a01b4033879305fa008c1298935124624bc494897b0c2613e440286910096037c04a40238112356c4d9806700da00a466f84a317862ff417a8dad004a346c2d78d311822003461e89a9175e17344ad821b0d36126457882d501b22c2c10b82450f8a27b42a88023198e034c44d84b70d520cb41da863d175e26a45fe8c11135a30f44d789a7167600fc59380dd06ea2aec32881e5008502464bd89ae8087155434a402380da16bc0128d1b1a6230f40338bc300522ff417a89ad1366001c2488baf12b626a42e6869b01b209140068c1109322c2c66f8023135e086c16a82170f8a02246ad89ed0aa22bc425189b7079a064c03782c914b60b5c21a8dad0732086403a87e3069a15744d38043007e16440788b2701ba050444d84b70d520cb41da863d01222cec2d78d31187a2f0c608895b09322c2c10b87c513da0f1434a8d9d0d7a0f243a3409187f602bc19880b705c9008e4d789ad0f2600b417e8007136e0f3425184910052064c03789b3059219b44b68971147a0094036806700ca246c491892f125225ec30984f9100a1a4402580df012a26a427a844b00460e6403a84250aba269c2f380430c1d008e4d689b300da00940038029135e1e4c01682fd00ca26dc1e682c9123624bc4948067094619b4491880512e225ec309869109f2012c06f809513522f0c5d7895b0b9a1a6c01186bb09ee19f40b480890922064c03782d717fa25b468d879d0e8a076404880af08c102564db83cd094612440c9806f05ae295c111871b0aba1f3c1fe85a7040e11fc53987550a9e239a016c9ad000e26dc1e684a30922064c037834106860b5c4d982c9135e19b44b68971147a01b43c981610c6a18dc3938057015e00b43558253055e0f944d387cf126a0994111833100960c0c05a84eb0b22178c19f824d09ee10ac2a9816b039224bc4bd827f138a224c50e402d936626b400389b7079a128c24880290326019c0368c3d0e3e30a460889a90b9a2ff45e18baf135e0b240128d1b0cda0b5c03786350e4e058402b80af0112256c33d80230122086c5788a811a62356c2d78cdf0282226c6d682f511aa2c2c10b87c513da12dc43783a10f6a09142a886a9010a34e44b88763125e25ec04a84cb005a331c0c68d9d06e502462d78d31178621bc61e82f51822235458583a10f6a091466f82170f8a356c4f68551135226b46d6896d12e226bc3c984f712f61dbc1c98a810282226c25b86a9065a0ed431e8aef1576331c1cc842510ee132a044c981135d020e6d68a851a6234e42d7889b06e61f0411f832c805326b40418953094626cc164859900de0e0416b8029135d020e4d789ad000e28f403685bd0a4e269c302808310622672041c923135e01b44d989a70c0a26b40038a3d0b7a149c0e786e1136e0f34336849100ce1e4c04183df099602bc02b816105fa1e9c3ea899c810720844d34007936e001c4d3402d87321092014c9ad039e23aa003c9b3135e19b403689ad0ac60a3401480070dc2021430e87030e021c1c07283a3142d001e014834106860b5c4d7828d135a158c4d982c9086a128c1e6866d004a01b40338793005a07743788087010a02241cf808304a619fc536871b083e1f3c3b3881b01220e741c783cd0946250c48f82d30fe611fc4b3896507be11ac0be87ab000e0762048c09102462d9c3f94083805202241b68d5b073e26cc4d784a3135a00b40ee8087010a30f40338bc317fa21bc66384490de2) (ReplayFast.packedGroup 6 0x1c01387cf126a26dc4d9803d135e001c4d98981002a009c01d896913e62f0c34486730dc2215447c83d70c5e1c2c33089a917621b3c252821b0852124c3c5403d97fa119434487d30c76094c0f883e5006e142c0c9403787ae024c36640358c92219c15a892d178500b616b86848053009437b8bfd08ca05b459d4025936626bc4c080230852159439282d70325008e4d989af13020cdc0c38b430e46064a00ec4d5062100463548571068900364648548800f26cc00384a3136e0f34244800d05ae064a006c9b7086a001c24483cd059200440c0800d094626bc0ed8473132e064c4da847f14ba295c4d589a9126e0094011800309fe269c548816100ae1614057801d00de1cbc43e85bd005100764db83cd0946001c244801d08e6346c4da85af1a6230f45fe8011032629745e182f514ae26a45d7895b0cf6119458582e7135617344d780250046131c593821b05aa079c1228d9d001a02f44d385551676251c3e2839b000613fc05c893703b6134c6d6818118260c4c66f82eb0d2a34e41a38143150a20b4354890b16120264061402981721f3c19f84e1018500964db83cd0946001c2448473136a00440c98a5d14ae26a449b899708fe269c3e78120804730f400e8bfd0022001c4db848909460f340c98a5d17860bd452b89a9175e256c33d846516160b9c4d585cd08e626d42d78341132e11fc6ce8d1b1a620f7c01285f304360b540f38245004603441bd806f0e62269c2868a8f04d6018466f8057128e050405787c5068e03a447482790a7e0cc2011c01d17fa004400389b70912128c1e6819314ba26ac52b89a90b9a30f45d7895b0cf62f0c239899708fe26d41ef80250b8e2c9c10d82d50046153c6ce847b03620b244d3803509460b2400389b7091200744cb847f079a11cc4da83df0a9e00440ed819314ba26ac0118025134e27e44d787991a3616bc6988c3d17fa2f0c17a8a5713522ebc4ad867b08ca2c2c17385cd04360b540f382450be6367421a8029151e337c016879702e205043e2834711720e6c6ad80e8806b331c45c88c71ab600d401b81c512e225b413e8cdf04e500de6d68007094626dc2448d9d079a11cc68d89b50b5e34c461e8bfd0022064c52e8bc305ea295c4d48baf12b619ec2328b0b05ce26ac2e682d503ce09142868a270f8a27b454286a91676304c547877d103a337c041402d934e23a45698a3f10c20c6c36a4029810e1cac03a40258946001c4db83cd091211cc4cb847f004626d452c4023936a0f7c26687ce803b001c4db83cd094600744628337136a004452b89a9134e26bc30287730bbd007600389b7079a1984012847f007626ac0088181004612fc014847f0046009425f89b5007626ac00389b709120f340088181094626bc52b817b0b8a00744bd89a706b61f443cc850702c2133431184f912861a42014c9511351009623f803b135626dc00383cd0022128c4d7843114ae05ec2e2801d05461f442a289350265008e23f83e1136a00ec4d58953136e001c1e682c90022060425189af1196269c3cc802314ae05e432981fb01a20a8c48d8923125224fc2568544804700ec4d589af136a269c52c88c7118611fc1f08011030226a421889390f620f7c131862f037e23e42a3890d09a2087c225401d800e128c30685c48023001c2518011136a26dc1e68489003a064c1a1802308ea26ca011c9af135200244d9401d804a356c4db8007126a00444da87cf135626bc4d387991786008c5fe82f5079a128c244899708fe076c2d78d1b1a62003461e8b3b10b61194585801d09fe00dc05e80bb104a1554014866d13661c6c15d8cdf01b2331c1228a7116be1f1401e8191114e29f448f802d019500f65d88b6105aa01cc59c8b270b060d3a01bc01d187a008c5fe8bc305ea2cec42d8465161600946ad89b7000e24d400889b50f9e269c6ce899708fe0f3425181db0b0e12240c98dad0b5e346c6988ad313661c6c09083df0e2a337c06c84cd048a231c286869d007a10d40038935079a128c24481930682265c23f81db135e094c1598731006d00f64d48baf007a2c9c3e7812107be153c1648c3d17fa2f0c17a885b08ca2c2c4d585af1a62128c4d48baf0b9a270c5b0821702821f145478b3913da01bc0e289710b4225b43e6403d938634e407482170cb900b65258902805302f405c87cf13561e642c389a90cae229c19580c30ef61dbc4d885a6803b30f40118bfd17860bd459d885b08ca2c2c0128d5b136e001c49a8011136a1f3c4d383cd094612240c98341068636744cb847f03b6161c26989ab1b5a16bc68d8d31001a26bc001801d0bda1f744d982c9086a1c6c09083df0e2a337c06c85a7099a153c2f88b27048a231c46181d30a1a085c3e289ed150a1a7c01481411a72226c0748373065a23a466388a9076a043408586ab115e18f44d48baf0d2a08e46098971051500a659389550bda2ff45478b3900de2ebc129802e804b26044d74023936e0f3425180070912064c1a0899708fe00444da81db0b0e26bc4d981ff03fa07e42a680850ce2276c39889a70f9e26ac33683ef0c0a04840098407115a26a2009c0190e11004619b8007094600441ec847d11890046008800f002500464d984a30dca26044d74007936e001c4d580111416008c4d783cd1366002402a40119366337c00389ab0046)) (q (ReplayFast.packedGroup 6 0xa4435086970502098c2ec88d307be2f0c5ec865f10d62d4c2688887004a074c1f881a314e2010412c84af1a3607ca002ccdf000e26bc4db800309123044248866d004e16bc6988cc7136626046ad8c3d0032001447688ef005a29b412b8735164e142c4bd897d0c9204c422489a71676062c50b866509c616f44d48bb10ad6211c5378b0b129e29c40218007135e26dc24489ad134e158c3c985e3092219b449a8027007625a437087710ab61cf407280d705321bf42a384d080872ff43d185ad04b2010468d86f30f8a27b42a88034808326cc4d78981072a0cdc4de88d8806b346c00380270b5e34c44d78cc7136626046ad8c3d1b3a010435e806a805b001c4d789b7000612244d684910de21e4c2b0812d0c32001400c866d005a001c01389af136e000c24489ad09d62c9c24886f10f2615840968619000a23bc4768019126a1734048892712fa269c59d818b0c0a285c4698bfd0aa60d942f18227004a1a1c3ce81a50a6500b601389af09d6158437880a911de23b449a89a70c0a285c356897b124e178c27b810f02ee1e0c44087850f1209d42088a8b017a0bb40d2402599be30f466389b70006122460886490262112432f82b5175e1f4c43a8a6f0b5a2c2c6ce8054803f14340354005803226bc00389b7000612244d687930906124433689351366260401389310a1625ec4be82cd0fea1fe400f8a5b13ae00b405985610c3204b4012845b08a600d44d789d70ac202cc3c987cf126a269c1268605142e16f446989f90aa60d941ab85e308560cfc1ce82ff040e01dc12183df04c618c43ab85c30a9e001409780a702f900d64d48007004e26bc4db8003091226b42b08269016626cc4c08793059a007c5a18d1b0fea1fe44eb85af198e356c61e845b08a6269c1268605142e16f421587e9033e0c7a016c9af000e19b429b828d134d00963fc87f5059a241c2cc4019800e26bc4db8003091226b4248866d004e20d401280431366001c01389af130226dc0018489135a1e4c16b88350cda20c428580250a4a00b41628735164e249c477897d182212443e789a71676062c3c08a1709c6234c4d48bb10bc60114398801903e21afc1198035000e26bc4db89a903e22f0c61e8cc709123044324813108922ec42b5884714de2c2c4a789ad004e16bc6988dad1302356c400811114220a643708bfd137a058c68d80ee806b00d41318d1b137a213c07287bf11261f82022c007004e26bc33689b7000612244d6878114c20b5c51187cf136626045a187371a3600d408581110a5a174c14c40438a6e1bbc2644035987a331c00389af136e000c2448c110c9204c42248bb10ad6211c5378b0b129e34c401385af048a337c53889b31302356c00a828116be1f144f685511b3a01aa016c599003e16f439b820e804b26dc0018489135a158c4d340198f2618d406280bf0246052c1a44011935e001c4c08d5b13da154425b8d9d105a0042001cc3d198e00d4005844900062c2c4a78d9d0031002e25e800b17f9006666f8cc7187a000c5858a71135e001c01385af1a6226046ad80571a360914286850b00d61bdc00c8025000e009c3e788c90086152416e802d13590096593816d167500666988007004e16bc66f8cc7187a000c5858a710032015c68d89af1302356c122850d00d6142c3e789b7004a2c9c464851d0a920b745fe847f05ae01fc236804502e500964d38007004e34c42d78cdf198e30f40018b0b14e2006402b8d1b135e26046ad82450a1a01ac447850b1b5a019c3e78935136e26cc030802517fa01fc35e82d514221e8c608806d00e601d44db83d5136630f41f280790c760a4c59d407983a62cea03ac7370d0a14b43fd883100ea040442684c080eb2ec41b48b3a80e7001c4d789b703b6009c02b866d1366064c349858706860d8c0398475144a26a405787530fea0542039cc3d03a62cea036c72500de064a035c007135e36b44d989811ab60054551833480cf26bc00389811ab600542f086c914620bda030c007135e36b44db89b31302356c00a838880af26dc28580228033337c6638c3d00062c2c53889af000e009c2d78d31136e26046ad82590a1a006401e850b004501564d780071302356c6988cc7003236b400a8aa31456006a01eccc7108a34c44d78dad1302356c68d84fb133e001c4d78dad136626046ad80a5002236f46df8841105a233c0234029804e232405581b88033001c69889af1b5a331c4d989811ab6005405f88410502006a001c035003200d400380270f9e26dc01e8055000e26bc4db80151496244c4c380030a1600a40128bfd056a1922014c007004e1f3c4db8029164e232435e802311aa0034308802d1821015602a89b71402010c2328a6f17fa076c3ef868d0a3901565938a0100ae015434487d3028e19445024055964e001c01387cf136e015c4d38b1b02da2cea01ec035007900664d7800703da23546098633182202fc3368935002a009c01e813b122a006400389b71366009c34487d3088218ec0f8823d0b020f9457d8957038d0066232805517fa1dcc00c83cf12d2039445186d680af11945fe86690a16001c013846517fa25a453781db136626bc00a8023005201544e4836b00320f5c0d3899904ae099414e405588ca2ff401d8bc313522ec424988aa8087001c4d78027119201145d8856a807b) (ReplayFast.packedGroup 6 0x127459d87cb00fe005c2208dbd16120a9c1f1805d0649005e00d811703d606dc54081c10425004668d82450a1a00d43d185e4800b000c4d5803b17fa30f4663846708920fb45e28007004e16bc69889af136e26046ad85e508ca2c2c4a78005135a304c03f87a31472367466f82590a1a113401a400599be001c4d78003135600146ce8c3d07da00ec5fe8bc50bca11945858cc7135206f45d8821b05aa28e455084670892253c01385af1a6226046ad82590022142c00189ab00762ff45e285e5187a00144d481bd1762086c16a8cc708ce11241f684651616253c13289af136e26cc4c0844f0d1a2d0c020802303ba034436785bd09221d746ce810900a900462868034800b30f4663800308ce11241f689ab00762ff45e28007015200a459385e508ca2c2c4a787f9135e02c405589b3136e110401385af1a621f3c49a8015000a07744d38b3b19be29c400b89af0162001c3fc80ab0152337c00a89b3136e24d401387cf000626ac22089a7002206d459d800503ba13a43ce8c3d198e119c22483ed00762ff45e28029164e17942328b0b129e09942d78d311302356c13b850b0d1a346c12280250ac600ec00389b7043625545d78b530b4207c412985d90366227c1f28037046d009616a84fb13da154416c401794620ea40f782a10fba1cfc4aa8871108a2aa43e2850b135e26046ad89ed0aa226dc3468034802302a405587f9016217840e082a10751002641d81ad0c7d00160018bc5000e02a40148b27135e26dc4d587f9004e12843e7893507ea13a43ce800503e22ebc10d803b07aa099428580170af217945fe8cc7136626046ad8015187a269c59d800905aa193c1494009935e26d400485af1a3630f45fe83be800b142c00389af04ca26cc4db84411302009c1f288d90e6e16f406880cd00da1b3c39889a708421034248875d0546224402581090a220b3a001c9af004a02ac05480b10086001c4db8003004a001401680111282250c0138045118e230c2858395091226b44d989af1302269c1a6829914321f640204045805a004400380250ff202a40558005128626bc4db8003091226b43c980270f9e24d44d98a751036032406384a506a625ec02089a705620a62021c9a90e12269a016c011136e0774285868c8023009405480b1015626bc00880450e12269a008c007000a25044d789b7000612244d68943004e004446388c31346346c61e8cc718221924098844919be1e4c24885af1a6226cc4c08d5b005a211c5378b0b14e21ed4122804316be1f144f68551008e284442281d4808f122460889ad135e1e8c5fe87d90532269a021c007004e230c46389af136e12244d689b3002a0a041138a068023346c61e8cc7000e26bc4db8003091230440128649026211243fc80051282250c4d687930922009c2d78d310f9e24d46d689811ab60c2c40d80f7176215ac4238a6f16161ed41228043008a0a0c30c897b0d461a64158874502c61a2c35f8bd917fa1f1457883cb0021011668d8d31000e009c2d78c3d198e26bc4db800309123044324813108922ec42b5884714de2c2c3da824519be29c44d689b31302356c3708bfd0f461bcc3e289ed0aa200d2021c9b7000612244d68563134d0096285802503ba001c4d789b7000612244d686e10d1a275c00086f10a4a1bbc536802707862ff46088a23126a331c4d98c3d0c9204c415a8449008601143d187d303e218ec39883e50e6e174c4af40458a1600940ee8007135e26dc00184890d1a346c0138cdf182216bc6988cc7136626046ad8c3d11822c2c53887b50de609143e289ed0aa200d2021c007135e26dc0018489135a00943708bfd0c920ad428581dd0d1a346c4eb80270dde0f0c37883310faa337c60885af1a62331c4d989811ab630f4344808b0f460364585824514e21bcc3e289ed0aa200d2012c007000a25044a189af136e000c24489ad004e1f3c49a897b124200944d3829905621f64461881a804b26bc0028921123a25ec01289a7135e000c2488007136e12244d68561050605843c98619025a009c41a80051282250c221866d0f9e24d42c886ad085613dc032810f02d2220c44088d3015e27142cb83f312221d5c4828149009d009666f8cc7187a001c4d789b7000612245fe8027126a19b44d68793000a24840128b270c920ad4248802d14de2c2c53880d918221e8c4bd850b1282250c2d78d311b5a26046ad804301a2033c4d3828d1122262414c83c304ae0cc43518699075a00043ea8bc317b2234c4e785a110f20b8c11389a31a362a0412c8642808726cc28589af000e26045a18d1b187a331c4db80030912304401386490262112466f85af1a6229c402187b50489010e4d9850b135e001c4c08b431a362ff4002892112f625044a1844319be26dc0018489135a1e4c6088491004e16bc6988dad198e356c61e89a70ac60a34448898903360a641e18331020a1a8c05788c30ca61a241f982271346116c22987a312ea2d7c50887c5108a011c008402d8d12269c3518988804b1f3c55685bf0b4a13da002c50b0009006605b80b5072100160028cdf135e001c4db8003091226b43c98c11092219b401385af1a6224d46d68cc7136626046ad8015187a269c59d8563051a14242838a0307860e4409880b50de213ac30285910556154c4bd897d08920c644488b2717fa))) (q (q (ReplayFast.packedGroup 6 0xc4d387950572158c00480d100de142c2cc85bd0bce0eec01385af07660e641b0804b1a6230446ce8d1b1676280c0068bfd056a356c00a8c3d002626dc00189af130226cc4d3879505720024068850b07320d84025844103e21cc430682a3059e0b6a009cbaf01da11943d18b0b136e1c94220846d046e11ec50980af059e337c06c8315077a084412281c104ee284428682f1042e20d441883c7007227b45e2859f16c20d1457887ad15020e342bd4011935626dc284872500da08dc104828d03160f0c1d687f08013142c4d98003135e26041cc83831676280c0068bfd056a30f44db801308ca2c2c00e89af000e26044d9800307320e0c4db8013004e0ae416589a713f200345fe8b3b002a30f403f80191366000c15c89af000e26044d3800d17fa30f41cc8383136e004c03f85630f2a009c16589f9002226a40048b271192180c4ff848b0ba203542d5875a801326cc0048063135e001c4c0800307320e0c4db801113522ebc22082b9134e00345fe8c3d002601fc2b189350fc6009c16589f9167600541498b5316a21bdc097860b02ca1d3456f8a1110ea304400b83d708aa1a9413b822d04c60c343cd852e801326bc00389811366000c1cc8383136e00444d48663175e110415c89a7001a2ff461e801300fe0d0c3f18027059627e459d801500b60f9c366866f02b600240b282d516c22f1400f89af134e158c2938795004e180c01f84eb0d4e1bbc1c8401f964e25ec4be829316a62d444e3812f0c1608a456f827d142211ec43a8387182100664d58bc3011a01341298317003e269c2b189ab0a4e19b45e187951676009c2e6875305aa0064405897b12fa250401189a71192160c21782550c21008e5938955027e271c2d08a7b083a165c4878224803f2ec41018b61164e0b5446482c70925007666f8007135e36b44c089b30006009c2d78d311a362cec501800d17fa0ad400585b71ab630f452681e70676085c12283c70c8627b42a88d9d000e26bc6d689b7000626cc1cc89810fc6009c15c82cb134e27e452d85af1a62346c0068b3b002a30f4542806100d6019c05280c10c7e02b46de8dbf161202bc5938409119e0c6c02480f10ffa00ac1538397059e2ebc22088368037004c4db4017936626dc22087c70352160423d83c480230d041a189b30021004e1a0834313662cec42d80ed175e00460f88992801b26bc00389811366000c59d89a71ab600540138c3d007602844d58bc310b619b46ce89350f9e25a428583ef1a6216bc302801313522ec45b0800d0ce62c2c00b801100361474593401b8022346c00189af014230f401d8bc3000e26044d98b3b10b600343398b0b135619b43da8cdf1826009c49a87cf12d20fbc4d3860500262ec42d78d310a1636746d685b71ab6233419d83b70a1a15b4030806701c1005e5a184291a36124c66f87b514fe091419d801e802326dc39280cf001a26b44d980030a160cdc15b85c4801b001c49a89af004e1f3c01d89ab0cda25a41f789811366000c4d382b90c0a29b44be850b136e1e644bd8399002a1b842b1834d133a014c29283c3072205445708443128202bc00680d10e4a01bc1788071156625b43258986801b001c4d789b300060ae401d89ab1302269c1cc850b069a009c302899d126a1f3c336896907de0f0c53681510faa02bc1c884430a4a2b840298563002a2d0c4fc8429130e098c1f9816100bd001610b83c68007337c00389af136e005400680030382142c19b89b30046003c51182c50511000e00e825b0022003400189af1366260437786cf094a2d0a001c003135600ec5fe801b187a2f1400b8baf04360b5400689b7000a142c007401d998e000c4d5803b17fa001c0138011003630f45e28017175e26bc012821b05aa21144d48663001a0fb42328b0b14e203644d989b7088234c449a8015005a09ac47786ef0c4a17bc0b0802907a60b1430682a3092e07a45148d9d0a5e269c429840b003a12443c680548053027423e8395136e26cc4d78007002a003c398802f161200a402c807b08ae1174154402d800626ac01d8bfd003630f45e28017175e086c16a800d136e0014285800e805336b44d780071302356c00a8d9d00d1003e4d989af1302273c00786e4800b00140038027078630f400183ed135600ec5fe80110036119458580d9135e00044eb82571b3a269c2c8855300a900964d487cf00a1005e00189ab001a027419b8395002200144d98007135e26dc2208981002a094c00b802500020f4c16282a313ae0a7c4d3826100ba142c167837f07d600c2012c003135600344db89b30c76142c4e740178076094c4d9863b013a11f44db844102aa016403d81ba801b30f400183ed135600ec5fe801b08ca2c2c6ce8d1b0022000c4d5803b17fa30f466384670892001c01385af1a6226bc6d689811ab6253c53882450a1a01ac03380bf100200f450883a50f460b5460886f70182001c01387cf136e12240ed8017164e02b400682d712ad006e5e285e4802f2f144aa8b3a8023000c4d5803b17fa30f4663846708920fb45e28007004e16bc69889af1302356c6098a01161636744a78a71002230f4663800308ce11244d5803b07da2804585894f000e26bc4db89ad1b3a076c0af848904be134c6098bfd178a009c2d78d311b5a26cc4c08d5b002a11f43468661093e) (ReplayFast.packedGroup 3 0xae400084a5156500064d780071366000c00a8009019e003400881df00de033401081c118222ff459d81dd14162bec0008013178a1f2c3d18c3d05721b3c4d383e9164e0b8c00881dd135e001c4c080271b5a269c3ca8563001203442f38d9d1ab634c468d85af187a00345fe8b3b14060ad450580cf15f600040098bc50f96119458582e703ce0914286897b12fa0eec0528a8519be00144f6401380de26bc00389811366000c4d3879501a20ae401389b7139a1c942cc889d0b7a00e441a85568023002403789af000e26044d98003134e1e5406882b90732009c28583610b3216f400889af000e25f44bd89811366)) (q (ReplayFast.packedGroup 2 0x34c44be897b0a16260459d8a03001a2ff415a800b187a00045008b0b074226b40ed8d9d0012034468d89a71ab600543cc89b71b5a1c9430f8cdf0f6a0dc400d824500fe143410b83c713da2a140528b0907760c6c1af804b061d0006004800100de26dc0ed87250a16187a000c9b7001226cc0378003134e) (ReplayFast.packedGroup 1 0x135e22840008003136626dc19e850b001d00064db8007004e000c00080050a1626ac0048725006500160038027135e26cc00182b90b5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800086000806000000000000000000000000010084000000420000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800086000806000000000000000000000000010084000000420000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800086000806000000000000000000000000010084000000420000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 58, 86, 91, 100, 205, 206, 215, 229, 230, 235, 251] 0x800086000806000000000000000000000000010084000000420000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
