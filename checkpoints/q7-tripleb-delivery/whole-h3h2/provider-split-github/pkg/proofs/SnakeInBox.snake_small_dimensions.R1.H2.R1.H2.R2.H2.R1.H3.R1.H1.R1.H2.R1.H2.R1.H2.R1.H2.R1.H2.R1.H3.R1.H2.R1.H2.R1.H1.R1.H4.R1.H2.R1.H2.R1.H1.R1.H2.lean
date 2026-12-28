import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c69857)) (.fork (leaf 0xf21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba16c2684b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd8daa248)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0x10413f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1288a0)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43a85d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc9d8c240)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1005f93f0)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdf5b736c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc33857) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc2d7e23c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x72064)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xfb5ef25c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1d239452865)) (.fork (leaf 0xe618c29833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12a824)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105e04406)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xd618c2582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622bc568a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdc5b124a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11d88a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x87)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x108a0f) (leaf 0x13783e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be35c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x111197) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe7dc838e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3345686d)) (.fork (leaf 0x2022043c841) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcdd94242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1035ff260)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625c49883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021e43b869) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc658523e)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfe5f525e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5d64234)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1141fb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12b826)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15623445883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd55a3246)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10960b414)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1b43584b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10f18d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12589a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce38c63867)) (.fork (leaf 0x102175) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbcd722e2)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f470881)) (.fork (leaf 0x1ca2d452825) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce39471863)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe6dc6250)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xcbd9031e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1025fd260)) (leaf 0x3a43c86d0d61a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 23 4 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x12e25449883) (leaf 0x146685286))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xe0dba24c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xfc5f13e0)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10c145) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x10ea1b)) (.fork (leaf 0x10f19b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xeddd4254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x114a27)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x123816)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdd5b3364)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5a034)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf95eb25a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1e61d439853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728e3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe9dcc252)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1131ed)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x122814)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15a2944682d) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x131832)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1101df)) (.fork (leaf 0xe21bc3582f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe3dc024e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021e43a839) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc7d8830e)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f73ec)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c71867)) (.fork (leaf 0xfa1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb7d68236)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2b4528a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2444688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10a60d418)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19a2b44680d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd9dac248)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee39c71867)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd702de)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf45e1258)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762d459833) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe65c5250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xcad8e240)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1308b0)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c457891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a22c448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe05b924c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc357f2fc)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea19422825) (leaf 0xfbdf025c)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x103145) (leaf 0xb2d5e2ba)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17626c4581b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xecdd2254)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106e06262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1e634c59873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbfd782ee)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf85e925a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1021c437831) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1a233c668cb)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1298a2)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10e1ed)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x103e00260)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe35bf24e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e43a869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc758723e)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf63ea)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239c718c7)) (.fork (leaf 0xf21d439865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb6d66234)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf05d9256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63d479873)) (.fork (leaf 0x15626c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd5da4346)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c45782f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x109e0c416)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be35c4b857)) (.fork (leaf 0xde1ac3184b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xba16c2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2444788b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdbdb024a)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbdd742e6)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x85)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12d82a)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e6394718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da394668c5)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x10d197) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe75c738c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043f841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x121892)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2f4568ab) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16625449883) (leaf 0x144858))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12789e)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x106a0b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x11f80e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x110a1f)) (.fork (leaf 0x11419b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xee5d53a8)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023c4768e9)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd45a1246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110619430))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdedb624c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e80c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12e8ac)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb0d5a2b2)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xeadce252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd0d9a244)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda19416825)) (.fork (leaf 0x17a2b44682d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105603262)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1181df)) (.fork (leaf 0xfe1bc35867) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2d459833) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a25449815) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c124e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x102a03) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x120810)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xffdf83ee)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xea1cc32855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd7da8248)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5382f) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e41a)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d21e434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19a2444680d) (leaf 0x142854))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd95ab248)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149862))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2644b893) (leaf 0x1458da))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe5dc4250)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021f42e83d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xca58d240)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x130830)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c457831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16228448889) (leaf 0x145683504))) (.fork (.fork (leaf 0x108159) (leaf 0xdfdb824c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc357f23c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x73066)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1da39452865)) (.fork (leaf 0x1e61cc31853) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb255d2b8)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12a8a4)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd1d9c336)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106605262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1822c4578ad) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdc5b1360)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21dc33857) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbf57723a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf7de825a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c437869) (leaf 0x1378be))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c678c7)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x117197) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x129822)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x20220438841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622b45288d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1035ff3fc)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b448831) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe2dbe37a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e43b859) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc6d8623e)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfedf625e)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb6565234)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12b8a6)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x141852))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc4782f) (leaf 0x150870))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x109e0c264)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3184b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63cc718d3)) (.fork (leaf 0x11318d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdb5af24a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce38c53867)) (.fork (leaf 0x108175) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbd5732e4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf5de4258)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762dc598a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc638a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x121812)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x17a2b45588d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x1025fd3f8)) (leaf 0x1181d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 40 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b435865) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4568a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13625449883) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12781e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4d82302)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb4561234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x10f1fb)) (.fork (leaf 0x11219b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xee5d5254)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1922a444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x123896)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12689c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc157b2f4)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x5b036)) (.fork (leaf 0x16e2bc53827) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12e82c)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1e61d439833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea5cd252)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1318b2)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1121df)) (.fork (leaf 0xe21bc3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe3dc037e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc8589310)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xffdf825e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8569236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf1ddc256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2444688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x124898)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x20230440841)) (.fork (leaf 0x15e29c4782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10ae0e264)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12581a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b452825) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe65c5388)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3b86f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcb58f240)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x101dfc260)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc48831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe05b9370)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c728a9)) (.fork (leaf 0xee19c2b837) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc3d802fe)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x107145) (leaf 0xb355f2bc)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x14785e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x107607262)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdd5b324a)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc05792f0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x5602c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1111e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe95cb252)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10f1ed)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b45282d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e003fe)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xe21bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc758730c)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xff5f725e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d439855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x101147) (leaf 0x11b806)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf0dda256)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd65a5348)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac5388f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x10a60d264)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee35c63857)) (.fork (leaf 0xde1ac2582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f63cc69873)) (.fork (leaf 0x19e2444788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdbdb035e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11d80a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12d8aa)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e639471863)) (.fork (leaf 0x1de1bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x110197) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe7dc8250)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043e841) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcd593242)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2b45582d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x102dfe3fa)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c456891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13625c49883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe25bd24e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43b875) (leaf 0x13065927a))) (.fork (.fork (leaf 0x107151) (leaf 0x11f88e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb5563234)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1121fb)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeedd63aa)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13623445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd4da2246)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc5388f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224446889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11e88c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61dc39833) (leaf 0x138840))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xb155b2b4)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x112a23)) (.fork (leaf 0x1b22644a889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xeb5cf252)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de39c678af)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846f8d9)) (.fork (leaf 0xde1ac3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x128820)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615429843) (leaf 0x120890)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x14c868))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1005f925e)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb956b236)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12c828)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19a2344580d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd85a9248)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x133836)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ae60a81eb182d10c63c78a550f191066394892b10cd081e103899c873f0e7c4cf440187aa0b52101c20313390fee32789530cf50fe61b7837505aa26921fbc541133d016e02d892f133d0fc64cb85010c2a17aa1efc9550cf50f7612886470af215c21edc62b0c5e0e721ecc69f07a50f5e3c88a530f290f56428885304890f4e3cf879904910f464ce81cd02c2080a1e3c95113490f06280879f0efd0ef61bd83bb893a11a21cec81507390ee61a1832f076b0b3c1688240873f078c3f4839d9032092202dc05b0cc50e662ca88530ae10e2e1b7838b134224f41bb43978a82264c062839581be0e46070824687072504497846e8703127c23443778e4e229443443678f6e1eec122434f88d20d2e16682cb04810d261ba884f1341078e4cf87e503c61fa21a0ce3b1c950ac61588c78867f0ac463b433b856231d219ac2b118e50cae1588c70819b03345c5431f819a2e22186c0cd170d0c2e0668b84861303345c1427b84f62df217bc27b16f50bd613d8b7885e709ec5bb42ef84f62dd213ec27d16bd0bb613e8b5c85d709f45ad42e984fa2d62173c27d16ad0b961548b0285c70aa458042e185522bfa16fc2a915f90b761428ae085270a4c56842db85262b3a14cc29915850aae14c8ac084ff2acc155827f15490b661558aa085af26342834275931e09d208ac98b022901864c5806085ab254439e889485831f0c1ac832c857f1834514860a857b0b1c12042bb8b1e182a15cc6110afe17a215bc725114a1d6215ac0d513290ace645873f19190ac6636800118dd0a7e5b0858716c50a3e344868b0d1a1a3c12487b10f6626c2144c34706650a0611a85990cf900864ca80d10042035a13ecb5304a22d5213dcb7116e6166a13ccb6113be2d8a139cb8d171e054e0a985bb132d03365bf82591701002e0058b2d1679002e15880cd05522c141538af7053e2b9c1498ad704f609e413e8281051209cc0058e491c8e299a005c00b14e909ce1398a8285130a24546428185022a6a13ec27d155509e613c8aba84f70a3c56440cd85520a9c142829305322c5c58c8b0716122c0c5798af515d22b8c5688ac3019a09fc13d8aa3154a2a7c5498119152103365598aad019a2652158cb1b16510aae1558a8f049a2a42155c27b15250aa657c825315f50a9e142829f15c90a1615382a9050a09fc13d8ab5156e2abc5518aa5153e2a4c0878a9085530a6456242a785262b4a14fc29f05320a3c563429f85262b5214ccabd00062afa149cacb049e2b32147c279050a2ae213cc27d04f22aa213ec28104fa2a62140c28905022a2a144c289051e391c7228a64851f002c539428984e62a02142c27904fe2a9a13cc27d04f22a5a13ec28104fa2a22140c281050a39147218a62850b002c538428184e629fa13fc27904f62a5213cc27d04f22a1a13ec27d04fe390c7208a6084ff002c537427d84e629f213dc279150a09ec13e8e3f1c7a297213ec00b14d509ee1398a7884f309e413d8e411c7e297a13dc00b14d909e653d8273931e29da005c98b14d100260048a25001509960048a23001509860048a21001509760048a1f0015096e0048a150015001e00489fb0015001600289c1000d096600289bf000d094e00289bd000d000e00289bb000d000600089b90005094600089b70005093e00089b50005093600089b3000509264c8898d1359091e4c7898b135509164c68991135109064c5898f134d08fe0058987001108e600589850011087e00589830011083e0058981001108064bd800a83ff25e400541f792e6002a0f8c83f001507be3ab800683cf1d5400341e58ea6001a0f1c74f000d07863a5800683bf1d2400341dd8e8e001a0e3c745000d06fe3898002837b1c4400141af8e1a000a0d6c7090005067e382800a832f16c400341958b5e001a0c8c5ad000d060e2d5800682ef16a400341758b4e001a0b9c5a5000d05c62d1800682df1684003416d8b3e001a0b5c561000d05a62af800682cf1574003415f8ab6001a0a1c559000d05062ab8006827f1554003413d8a6a000a09dc533000504e62978002826f14b400141358a56000a099c529000504c62928006825f1484003412d8a3e001a093c51b000d048e28c80068243145c003411f89ea000a08ec4f3000504662778002821f13b40014109800e13ac0024103800e13a40024101800e139c00240ff800e139400240fd800e138c00240fb800e138400240f98006137c00040f78006137400040f58006136c00040f38006136400040f18006135c00040ef8006135400040eb8012134c00540e98012134400540cb8992002205fc4c7001102f62608008814712e40044097896e0022049c4b50011021e2598008810b12c40044083895e0022040c453001101fe1b3800880fb09fc002407b84f6001203cc279000901b6128800080cb093c000405f849a000202ec13b0009016609a800480a704cc002405182060002027c1010001013607c8000809703dc0004047810a0012022c07f0009010e03d8004808301e4002403f80a6000201ec04f000100ee02580008063010c0024027807e0012010c03b0009007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xebe1d789a08d43094408245b384b216ca34fc24f00a9031606289928187030c4c94023849a008a1dbc3b713410eb61d689a087670ecc4d043b1876226820a2c2590289115e12e8456830306044cb417b82f6265a024c003009105f60be899682ff05fc4cb457184a215c2125c00704951a7643689a08bcf179c4cb45e18bc2265a2f4c5e9132d178e2f189968d3721bc4d0469984ca25da34bc91b13491a5648f89a48d271b6c4ce46638cc6266233cc8651341195e48e89a48a9324644d240d381a62652068c0d1132911ae23589a48a0b08244ce420b84162672265c24f0a6d0fce36e899c87db1b5c4ce42eb8da62672004c00909950b861f683f3135d0a664d088c90a9214aa016c02d0a0a265a048c2eb01222d245a58b41167e2c6c4c980e716562cc458f8299160e0274584409185c22cac32b899316362c7c14c8b0701222c2233bc22b041905e60bc89968ceb26944a9864f0aad19ce05380a1048119c61a383308cdf265411b803301a118665e186191789106620c89a08cc30dcc120465f8012132a06bc0d7132913de126875d0a2613da15dc6110575197640f8827136117762ee8ab085c30b8459a447f88fe383a32dc47f1c19195e1708b3684e709cc56e45b18b622bb2322c14f02aa0af2319c99f0e5220c43f24631933214fc317c9990d1a199a315c99f068e1ca43f64601982a1a4460b45ff9a5a206c69745fd8f061e044648997005a264a2fcc6270372092400282468beb314c11a8c508be3308c60a8c1713ed17be66e87a119bd17b641089b08bcb0cb44eb83368bbf14fc41883bb87a6168c12442e38152083216ec929124a26c2154c33314020cb2153c817102626c2142c3bb134908d637e899d046a265213ec99d0426139a13dc1cf039a090213cc5990c05036e12684f6819b26643358a330ccd01b6028806d0481031e2c8868b0cfd02c64ca82b5139e036a005c2790bbe033413d829316de09f417182dd00160a1415382a9169e2d4458d80c7160e2cfc56c80b11325031e5708af50bca2c1c59f8ae9018e26522f2cb0315e22c0458a8b25165a2ce216ec2dd16222c6c59142e396360b8c5928b3b00162d422efc157173109e65d68bab0bbe2e6c13c8b9c8bbf0a4c5b582f7063e0bb60ab8b9685270bb42ef82e116760a4c1718b268bbf2d341708b2d16690b861498b1b16450a6613f8b0c852709fc16e8b1284ff0b842ef85e505260a642ee827e8bcb09cc56f45df8b622bba2eecaad0a2a2aba2ebcc5f000e31822e8cc99000a326a2e7cca70ebe32a22e6c9951ad20d946b345198a3226846f088cb1bbd14666ef842b1bc111fe28c8e0b08fe382228cc5191349170671582651c590b9671980091c690b8e16e8b1505ca16c41538af285bb0b8c2e0827305b917062d88af084e72b644cc8adb07ed055e5c68157171a09cc4ce85c1171d055e4cb8157171d172e2c286628b77166437b86828b632ba403b8aea8b5f335c6758ced19ba337c6688a09199116b62cc86f707f516ae12982468b532694496863b123d169e39387ec8b4b163c30445a38e461e0a2d0c77d0f0614040e382488b3f20bc41689b08b3b11fc47984708b171a3434583d28aef19a44cc43fd9b7e0ff46e0456f933e14fc415856e8ae7266449786648263181c2ae8131049115be4cf856514ae1faa2b6c55b0d4210ea2b2c7e3133d158633089988abf06ec4d7455d8c0605bc303455b8d4a1aa41e945599a5a34bc414899e8aaf269448b8a57123d0af616182bc88ff11fc2a489a088db11b44d2407b85f601ec18045558bca265a2a6c1530b8226720b6c16d02ea18122a4c93f1331150605483308a7b10bc0a784148a6b023c4ca43e987ce0fa4123453387120e1c1204531884610b44d7452f8f5e1ed41244205840a08344fc86de8a5b1f944cf452b90ce2682294c8df0c0514966df88a91b81148e1ce82fd0a43209441582488a3f26841f481110765147620d8a0708290d261a4841483e730540f98c168a3718c431789b08a3338247058931133d145e39984a90a1722ac45889b08a0f2f245ef45038e46092206cc0d9132913d64ce85b70db913ce3f6899e89e3238c26e44ef8e7a237c21844ed86f613ae220841289d3164c33d44e7840a2672272c403135d138e44c8a531139138621c89ae89bf15ec2b844dd8826285c20b44ad887e12b226dcdf304ba37d226cc9f3040910de0af843689af1cec44a44d59b7e370445988b50491134e4ca823701b5134606d8994899f0924266c7230fd9132637f82b4898f0dac4d040d5932a273406a44c392362924490407780ee2652260cd011a29096e6ba825b1aed12de70a84b6897f1ca44d044bb858a0cb225cc37b08d111de23b8e1e896f11dc70e44b58b6a16541ee44b39296250c4d844b18e52267a0e8c1d1133212be3458684895b0da420944ab932e17940ba85e28953225c52d889a892718fc2b8445b92b2116a244c5b70dea184c30544878c26185c4d8448384ba120a1f5cdbf07d63702241c42107c610d422b448191ce104a23ec79714521e5223dc77b14aa1de223bce1904c2386a233c5991129117e4a9845b8b3219ea22cc6d714921b7222ac79d118a1df2229ca0f065d113e2c98244889b26740e28202888b232446889a106de1052221c6031476181221dc79b0f3a26c221bc1ef0491) (ReplayFast.packedGroup 6 0xaf23edc8df04f11f562e285c304891f462e384148f8f053c120433986b2023c19c41dd8f1a1e440ee81308f8b16fc2de82448f8713f406d47b5934224f439486d289bf16f426f44af8b2212ba3d9c24907a61ccc3cb469d93421a6c34e87250b0609223d8c845108e091238fc71f0dad1ebe4cf853f0cce05ac3514427884e1e8a3d4c68514721a023d3c09b0e291e9645288a704911e8e20a89ed083919861b886608f2b009404c814b00451e3e13782548f0f04440bf404d809a012c2344785934a127c2348779839607241204737824a1a8238cc1a1034a091a38bc0a906b20ce238ac22904260524106471390860d2421389a08e2320c44cf470f85360a74120470d90962134122470b8e6e1b5a384c1bf035e2252383cd3d0e0b34846818d0c8e0726742db86e50d251c066cc8dae866b36246ae83348dff34cc6a346fd9a12348a377cd091a3917e66718cf88beb32e466645d79972334a2e7c5d70b9d174660d8c308b9b306c61b45c197de30122cacbef18150c261848bde82af055c5dc432b97422ee2179c15717650b6e5d08bb285670acc38c8db085670b6c15987171b150b6e2e68d9a85670acc19a87151abd0ace15987131a910ace15987111a690ace159870f1a3d0ace159870d1a150ace159870b19f50ace15985f519c90ace15985d1199d0ace15982db05e60cac64142b3856632ea16dc55305b61c2462445538aa61c1c61945538aa61c1460e45538aa21c0c60345518aa21bfc5f8455186121bf45f0430985de0c245e542ef82ae0bbc5da415785ce055c5d1454f86ca20da28cc61f036217e2249c5c3108e09442ca857d092509963778265105e233c49d897689b71c042a944bd91d22362228c95f0aa10abe4b68838848725b42a740638486018a155c451055d099e2288266822f12f408b427f84fe2cc415585c1168d0b9e13f82e70a322cca23fc4db08fd1d0626d87408e5b1cb43a047779b7a373a3bacdbb1b9d1dce6de8dcc8ee336ec6e6476f9b22369a3b6cd911b491d9e6a9833e8ecb34ac6a047639a5235023b0cd2b1a7d1d666948d3e8eaf340468b475599b233ba3a9ccdb19dd1d4666d8cf08e9f0c3466242b1987a0ac23a6cc3f05611d2e6098c268e9330446134747982630a23a2cbe717f5002e0058bd6863f002c5ea427f863e09fc587431f96162c82172ce2305c90bde71082e485db3884713409181222ef216cc0911775002e048800b17810a4e16c8ba481231d14176831f05ee02441498b6c8e8b0b645d4474385b22e9a172ce2505c911de70b847688ff381c23f47419c0a11fa32dce030cb51cee700865a89b7377426d472d9bb6136a2eecdd90bb91c6e6eb85dc8b63374c2d847199b2e173638b8d86867f359419f433b9ac60cea12dcd6104b617346b7425b84b635f238bc7150e2e356c2e68d6a8e2f096c6bc47159a8a1c4e69887119a361c3e683870d99ee1c2e67085f5999617461598cb6861b3224186430b990e0c2a17acc8505e9173e64082f285670cac2e785d118fe0acc64745d18ba232722e7c5cf19550ac662782b085d3313417442df98960b7a2ebcc4705b50cae384832b0bae31142fa8c548baf175c6314709985e1c1e60c870598061c0e5f686ff97ba1bf65e3830997620bbe0ab8b9e85cf2d1415541578b82055c18482ef16ca2d0c173415782ae2e422e0cb2f0a332c2c58e4273953e09ca1a0ca9d04e50b961a082e50b8238c2172c2e51c710d061a085190b8238ba28cc2e51c6d136e26d8df10a32379a26dc4db1bf517762ee8def0a3237922eec4db1bf116c62d88ded0a32378a2d8c4db1bed0cfe19f85cd1ae50cfe12d8d8086770cec2e68d708677096c6bf4335866a17346b6433584b635ea186c30d066a0acc64b43358ba23292186c5cf19650c2e185830d05663252186c5d119450c2e2e78cb085eb0bd418582b319250c2e2e88ca085eb173c65742f385e60bd41598c9085eb174464f42f38b9e32b2158c2b105e617d462e42f38bae31aa174c33f05d217d462d42e98bae31a216fc33b05be17d462c42df8bae319a16dc33505b617d462b42db8bae319216cc2d9061a02445b482f485b3055c5ca42ab85560c2c17982e916cd0aae0ab8b9284e70b7c2d8827305b60aac16c85dc8b1316244cc437586ea21244d046ed9bd223846f5436586ca26522d1c6890d1a1a3c34582490b3e168a1a7c9a509360d3a082c25102b2049408245ed9a5a34bc2ac85ec8dd326740a8827c8a73267c495862a8a6f093c29c85368b4f267c40e85a68b4b18442d2435f86660d7c4ca46e384a20db4085810480ab093c044806f00a913fe27f875d0f0114a601985150a511b7605481c10456058410644df84a2137a36dc24f00e601521fcc36907f107460e281d085730ae44cb428184560a0215bc005056d0e661288398877b0ef44d2466b860227fc18142ff860a273c17f4209933a139c4f582088cd326643358a2b0cd1035606a80d8896b214c25a445988b22672237c46f134911a623489a488e311c44d246678cce2662332c66513311b6600387068bd717ac4cb46d780021c5236ac25d11dd1b4e43489a084c309844b046cd800a1d62262c2650989030606089928d5b1b544ce456384a6158a354c7eb133d1a963f3899e84ab000412a454b80ee26442a546a38fd2267a293c0030a4d))) (q (ReplayFast.packedGroup 6 0x1c943c181e70cf1009609a81190489008e01280229183110420f486f93321a2c2c185768857232c146c42b134105de33181770ccd085e0b886048413082410b8999125e267a10bc9690516267404d828d0dd2265c10b88c110dd085e4ce809b051a1ba44cb821702b6153445c8969051625c41ac899492e30ccc4cf8711128a2192437c99d01361ba44cb899f11a2106c28888e1132a21ac30a85990c09149e28d852680cf019c43741e183c2225210bc9690516267404d828d0dd2265c273821706b226524b7c48f12d5085e44c821701360ccc4cf87110c6221924b5c47508e50a364ce828d0382070c38785e506b22652146c209051a2664497899e92cf26741098151040d23f60a888d388521052456c295110f0d542f2428d8412267404d8969052a0a6c14e828b04f6266414688ad0f3e140446a895306661a5c32b899f0e2221244688455119e230407d841b11c214444cf83d711b21e4c0ff888712ce1a0c33d896b0d1e1a2412189b103e21a8c29d854a9183056c2a685110fb522b6146899d12d2266414582090136254c4b088c10512267c456886491830d644ca42b78e660ada433c3d310ce092245cc6110b1a0afa432c3d311810a364ce809b051a0ccc1ac89948bbf33f46898d2510c912f621489a0851b26744cb815112d20a6c14e828b04f60a541048711133e25cc146879f0a2223a420d88e10f22254c2cc86970cae181442181ff025a189442481f711a6259c25e8970851b265c4b7896905161c444ce815105360a744cc827b052a082414685df0836238445c88ad12a522e638888fd1172253c0ff865692e7265c4ce821301360544103822f1329177e4cf8429134218cc46585de92df2664104896092db210c34b49698bca0d644ca496192a61f8a45fc8bf0f0523463cf88d092bf127423942b9932e18442bf82b9144e17aa4aec421135d16864ce82290b4125363088248929736e43bb885d128f37246e583eb1b5236ca4a2c9990d1a14fc1a049439a1a348469b434193321994517866684ff2c6c13f4273868200b41394941997a334249fcbc303522f1249ccd2d063a34ba498c997048e1c64494c029030124962c7889d032a182a490cd9d1b65247e4ca807501a1098e4cf872b1316098a48ec2ed05ed138613c859909c1246e5e18627178924665f58bf2922f163430581910d0924462c686830322182a456c167115924261ac890581b201ec1ca4903845e081a479c8f30d0922e61a18711133e0f4c1248723117213cc3c0879303e200b428982d70a9e2406157850891ff0e5406c48fd933e0f4c12488b90f2d23de69685211a5d23ce0af813f0d45059e0b581670d4523c634081710cf505a627981690a5923be38e86d6851b08244ce809b11de0a344cc48ef86660d644ca428d933e25544978837051923b60e081c3048123ae073852691d323444cb842913421ca4465812e91b31e44528879291a31404468884891af26741098149040d22be0b88197095122664cc868b11311df65e1861f17890f966ab87111ab10f8e63d872b18f90a461f283e2851b1c441cf42878e5221c2104c9a5115e08244d2899d01360a1c1aa8290850f26744d28287039e0734457809b0e1e17941978365051908262348499091e267404d820906860a2c19744e18246182a104c0fb01fa267404d83d311aa0ccc19e83450e221ba44cb85010efa234446b899d0412056c10884e10835235e288859911be185430248d586b22652432c7650e0e1d9c6a7876d0676219245ec07705f521fe344887e915f267404d88af06860a2c19748af933226944578469093e256c235899d01361fb446a899d01361ba44cb87e30e22267c45e85990d061a3446048d586660d644ca48c184920eec39188bf944e1e02457c9a5133a07340e7870f115e179245ec58b07a622b645686809177209426648b98e46077c27948af86b22652456c99f0a7e057c35147e38d161f8a454c53b048922664cc8217042615dc2bf8996912715c4122488f911e2652225c44b0011223e11780d090ff1a3c4d848779a4a34ea227c121089d21be02b869e90db34ec6a7486b933a08bc2d0c15b04050a3638883250b4100de01b8794850f026c1a1832f051a0a1c13d444d84561132434c081135d1cc61e982490e621e5a433c7250efd18362f1812d0bd1113e09684fb089e1832432c7711b1e21746d088639b6e3722430c35b0bc92176396871b08ee1cec17684b705ed0f8e1f189ae83a3071441b8a2d03a1215e346824890ab08c44d74291865a0a5c148827a909f16d42dc824490972fcc60445a18f3e03ec07e847d0a221e444738481083a05444cb88d10b4121263be8a4b0efd132e29d84ca908311043fb483f8d1a1514340483d8a56060c34d483b933a080c4f38504907313ec06d48378b1a1a2c3414173832e05cc34144cf8e5204be3bd812f0f050e7e4cf839f073a14fc267481b873a092439186a8901f0544405c4290a391fe64cf8729127a14b23fbc15b08251fc629d8664853326843948585053107462c681d08fdf2654054822b01a11fb64a0899e8fd7198c0b385768d3b26843d2869c8fd3267c49e86328fcf1b9427a46df812a026412043a78dca1f1436f438f871e0e9c23847e58396072438747e38b221a0a0c0c99702f627740c044eb829a13aa3eec16102c6) (q (ReplayFast.packedGroup 6 0x44e08989988c93266429d86490cc529a628886150c0d295607880f50b6a15ec2c98a5494cf10bc4cb46478c8e1924122452f99ba14bc66f4a658afe1a2c30885b294c7165c2b84a6180ea0d6417d4a5f8e462074354476f9886087462040918ede02444f88bb6812302445e849f197862f144f88bae94bb33d41648cf2937736fc4dd8dc094ab1c344494a539342161439486798cf229642954a4f93461f444ce41a7834e068c4d74a4982b60832523cd111b9234946db8d3b1446278a522cb9d0656265c5e68bcf127e2ebc16d4a41933a026c10984d9933a1364103444d889a2672512c177049127de4ad849b112927664a9863b0fc6215c34149a99a6e34e42ff8d190ddd1d2e04d84528417267427389d904151d1e3a58747182a305c60689f717fd1db64d0892d0a551d9e4cc892d0fd51ab649e8998806326841d9817f02f200c41f44205840a1ab21f1c76707c50cfe19f83e285eb0cfc3b642df85be0bd216cc2d917a11dbe0488bd287c726a43b7430d9352368a12dc25b1a663532185c30b07c60c346634a1f8616330a4d5c30b1981096e12d89aa8677354419d4a138156287a378c99f11ee189431085ec843b1bc410e89928de3265c3788998941303f450946ed81ee1bb20e8c63d03a11ebe3d7899893cf108451249918f7228223c3c787132d1d6e3ad899092db25b44d2498d931a26923f3c7e71339109e145842686ef0ddc4d044858fda1212045c033011513de27e84f69377101c4dd498b93ce2672351c6a3133d1b1631f85790b7a15c20a9c63d02a61b14101425f8e56262c12f406187ee0182195c743065501a64ca806901ad28fe11a822b0cf928f60548332947724bc32b4a3786fa0dfc1204a33934a14cc2354a318a660952517c9a50f7225444b64a259342108c4cb8585119a1062511cd4f0675284e50989a09443164c5074a1f815a090250ec92f0d2d28563dc89a494271e942c186d2941f15f42b84a0d83c20922505c6150c11282649789df8c76277a2b0c9990ac2198a052c09f014a090204ec09d1325271e4ca80d7138e03620a5c7670ed9022e045814b0045281617783090a0e24fc5d74a039a6e28064d58d4b04b5253630a894c90db21b419d46ff99ba282466f43358dfe0cd24ffc99d0b6e1bdc349446f934a11ac508846e93fb1a044fdca350cfd1fb63f6899893f3265411580d6818303044c94561948215824f9cbff0c020b9e6048c1e83e7264c58d82e683d707cc0f589ae93d7163c46f8605147e1822329c6110b1a182a1efc5470ca60f7a170c0e301ca0b841ca495d884a25722f8cc250be22ffc60449e78416275410149e5908626b63d2889c8f1f0df43c744f78b7213da272cdbf1b820ff427246a7982a1a9c60b4587932e084c0bd41b787aa26b20d9c1b3036e26ba089c1130b0e265a34fc0710d3d26ee2028247116626ea4f1c9a91b41274e06889d301a527862cd86a093bf2554491410d8216043436949cf80ea0c024e6c6e50f8a1ab24e5c643125e248a4e4c64f12a6248a4e2c82b0f4a27060018317048d26fe4978662937b01dc03a85ac9377000c12449b985f626de03b85ac82e305c430449b5925a248a16ac8df05a9260e4c1899c936708d434149ad92a2248a4c1c6f70e0516264cb817d0227044c2c489a0804325e4010807b048d07963c1812f03ca09224bcc99501be01ac06b4967933a026c4b341b197862f140d881b9048d252e03a82fa80bb05e402e817a90bb038c07289ae85cf09fc17388cb16551c7e12c82488ddb1c3438f45df91ba1e7446c43e587ca1bb44a543e593421bb46dc877713062172159c6ed07ca25e46768cff19ce177a14fc6ed10b909ce1f2897904e60f8c14f82b28ecf0f943b3433592f20f9419a45b18dda16c212dc3e504b51d0e14f87428b9f0f8c2e742f587c60bd2185c3e306151d3e1f1874e85b30a7c16c4293853e0a4a0abc273053e055a048c29f01210bce139829f05e5154e14f82730aa50c2614f827306110bbe14f827305dd0b9e14f827305cd09fe14f827304fd154614f82730aa2302a3a2c00b0e891cb6376872c88ff1bb423f47418dda1d022eec6ed0bb91c6e376871a8edf25e43b7476d92f21db219dc3e506750cfe1f28d55067d26ae4bc8d8c935325e46c7472b8e56267a251c4a3087a0d7411d8008934f04a4350426f84de0bea4d1c54d02a2265a355c16102c60902353c6ab0d4e09224cdc3550659030e4cb821302a205e2060c0c3138603024c8c73911dd1a8e3528a4b0d45263e3df87c1048926364a9896d925625b24c4c995011e035a18cc44902ba104a188c311063226ba1fbc3f71331261e4a985990d0526164ce815b0452082a4c1cdc90a492606139829f05de1864283497f885e05444bec4151436105a172c4770e7612dc172467d8cfa290433d49778eb61d74122463d8c7a2662229c28b06860c7e229833080170a7c18f897d175e25ec4bb800a92fb0b64005497b927e2e6a4bccd8306ea361214fcb6112f22d845b1897b053e26624bdc113132d25e64d0858916c509ce139899287c70f8c4cf42e59c520b924bbc2930121206e40d899e91af2674046822f11ad25d630c8b9c92e7267c29f882b0ac925a64cc868d12d20d024b8c9990d1a18bc4b4c13f0d011e1e0d0878691972d040738b3e83c3078444e41e79342) (ReplayFast.packedGroup 6 0x2d3628c8bc49697339c5664a25966e1bdc2cc89950cf61f6c047885d00ee28925a4c99512620e545834b47852602445658bf90be22fd40f982db0a0d2d1616288868e0b1c1469b41b39a5a34bc570831b062606ca5a1c07105f52d0661a82df19792c5658a8dc08b670d6433982a88b23164445385830d1616ca59fc6730d3d2cf62838bf484eb01ec17d873f04e92cee19f8a0114092ce628385c0966f0d644ca4b359a5a34bc49c82548cb70d6405482a8896f196c25b425590560952599c5c115512cc66908b2f99ce2b346864adf92562b7a594cd2510da1c02593c4e112492c963d2889a96472f0c5e281b104a62b72590cd19181a246461c8a871356302460f875319aa30d467582df14d632f43ab8b1f99a20aca560cbf517fe27cc6048ac0963b30d416f42e594461dc44f18db71b921c6c1724b199a4a28043b2870714460cfc502466f80ea19ba509ca13041928365ce89971a6e26a449c83170bf206c42fa85538aa6173a492c92514190286050807101a12c5e3b889e310c7218c14f4b15880a101c1234b13873a1cc412483d314a22c4639186cc961f1bdc45c46118e5224ac0b445e7811e114a2c0c6110b02179a303c5110c0d2c3631e89449617343c69089a91a052c2610c817a941f165c5074b0780d6271a568c6670cca08745684b05844e0ad22adc1c90e6d0f662ad83d8960715fc3344b0180ea274a57fc93b126a26c257ec0b7016a05ea57dc7c3048923ce34688f283bf17d42fc41c783be071c2794167933214fc0b3834095f318dc31c824495ef20643514af58e4e21c2544c34d15112bce4e9899495e308d430145cb933224f42e54aeb8e6a2baa577c63d040527fe4ce864f13fd0ce6162834306712bb62c985708cc70edc1d987ed0cc52bae459889695d302a45614381858a0e02573c9970c2215fc2f54ae58e521592390cbaf0e412b8e31d899892eb09ec234472185e625d2385c7210e152b8649c8247062f34b418b8d2e92eb141c4ba8980938334b46978939138223da55ec0fd02022b6208dc11b15792b7e394852c8daf1c8439c86d68c3f187c4f54add8c3e189c1244171832205c256dc7390f252b663d2889f09c61ccc2c8824895af0d645694ad5925e266210bc191042d2b4e15e832c93370b244cd4491892225aa568c11302fd2a061e98a80959f22cc124448d8442081a23ac9a508ea12342384ab98a161b3255bc12d0c091cee39d84b6953311d423c89ae950b1fb449e83ae94bb0b14456454186b215020f9ca9903e5281655c8a848e032ae452e870093032adc54c8a048563297455c82b087cb2ae41f242b394ba2ae4159476f956e2a644c0429f95720a7a139cab7153229743b782728bf329742fc475794ba1d5a260ca5d0981055e54c815685e72a64179455395322adc2a9430995322adc184427f953209fa283cab70a0d154655b8a990aa11d1655b874480172adc0058be717f911de55c8476896f2ae425b4acd94ba33f2565cab717c92b2655b8be294d7297467f40cd819a29aa4fac9a508ea123c238456d84a20ed21dfc3b7077e11c21ecc56d07b210ea4edc9a508e227d42354337865e276c19b4ac786b602a419648578d16215a562c10b0d4129ae33386690fda29aa331c1130cc52b0e1ac84ba90d30ecc4348093875e024c1d940859342269423a8471010a0eda172cab90e820b923d3c8ed0f4d2b066108beb0b812afe2be876c8b9b173416f4abd820e1a8255dc6ff19912ae6708895b1c2517c660785f08e6f042c39b4ab797b218f45ed4ab5885e1e8a559c09b06860cba558c9a5058a127c548c9a5152211a2557c733154d2ab633084149557278c6db47c782aa1f1a554c5d10b9d2a9e2898792954b1ccc3c949d1860627441824aa384560544109808d04191b4e08986d295430d6c047833085df2a644ca8b2d11960bba20bc42b082d2a7e1b78426953b01dc0684a9b83e62a66583809d16112a5e4d58cd4952b023c1994a93848201cc17d4a91943211b231fc63f0c820912547c99f06620cb441882c909e52a362178416951705640ae83b495130cf41984a4782aa053c1da4255862e209412a4a258a2a0362015c02d00561e024a5c4a7129518be16f8c1f18690ba63178a2485bf1dbc16f42b18ede1d1c60782b118461d3c61c875505d213044d5875919aa052c675877119fe291c14f45cf8ede173a543c76f05d11d363b7874c8e3f1dbc158427184e211f2135c99f125e14b212ac71f048d0166135825480a70164029817e950b36a41868db707ca1ddc6ce829f1b2a14946e44229933a08a41014a838136264a0dcc0290372161a4fcc07513f10f8609583e0808b0c1402282fa95030f5c28887b294ff269449787b90d2d29f614a844909b929ee69d870714f317fc68c4919984617c4300891894ef26642c586689367081c26c89b2929f26943278965129e195a53ac3d3077614044244a0b8a22282a4eac58f0c36182a4c2c42f02a210522d0c99d130a27542d04a73922e28b44884a678b6e299c3e84a71912a296444b491d9b520f12380c76f1b52165460f8c3505be32f46688ce719fa34346908d3714020c346db87770b8217442e785f50bf21bbc19a8d9f1b66372c38d847f08ee247425b865b0b6237146e385251b2a1c02537cdbf1b8222d44dd4a6d8bd6289c2f44a6b875e)))) (q (q (ReplayFast.packedGroup 6 0x1e0446184fb024209143c884df0afa07c43598b1697af17941ac899497ab34b46978939062e0c4c10c878712612f4e4ce827b04f92f46319833713292f3e39f873d14c12f361ac86ae97970fdc3194bc987ee15ca5e0c99311c2265c4cc82c517822ef424986d700c214ec5e3c9950fd22dca5e0c99d02a2026c13e81cd039e1c3c5618994977f20fc5d34af78a7e2bda5d0cba711b22a8c5d04bbd8ebe17941ac899483cb05a40f284f29777023c4ca4217842e1a0a5dcc1cf039a1c3a59fc3d317491e1614d8b3f0e1d01960328784976b34dc19d4149811a05225d9c8c311461a6a55ac28b15691c065118700948326740a88a409763287c66a4bad9a720cea02ac1cb00a92eae2888792972716343458b9297530e24299834b86961a7a5d3c3d30e622e9628888d89747124c12248938faa224a516ca2d0d092e86288839e970f10ac21784290d3614ac0c181e4800f001c4d84b198f4a1ec444e49cf8b32138430584c50491218e2608acb10c51abe24f89ce8aa72e74149809100162fdc3a38c0d18461d3c3aa8a871356335467587571196265c4c085530b8202342e68c2b197a2aa466885f5169617e456880491631154e5ce82930122002c5fb8747181a308c3a78755150e26ac66a8ceb0eae265c4c085c10b9a32f46688b4b15a234943b2870714460cfc5028a01009217e42fa8aa90aa630ac5aa820d84f6084c10643bd8c6a215c33440618faa0184122417782ee1acc35782be818b072c1de40618a261bdc13c4041818a03640208060811326540448b86973f10bc50d84150a7a05541a5878f048119b631a88570cd902b62cc81e081570a2c05580ad0a6626125ccc2ed05ed2e5e2cc8b84972b163c44b43f3933a18d437b83f297271a1451688368c3b27cc58e44c58c3618744d84149842605242624b9184fe0b6a5c7ccd5171b33ac5654b8b858a2e2a171c27b05c52e2e24d8468966726645f4860116652e265688d24970f01c406c43ff87fe26825c2c9590e7a29c25c1c5150c090ede1db89a096e3349c69d4b4d86b22c2e03a89c6836b2f0c0da8bc495bf175c2f78b4a8d5328ac3544add969a2f0a2e7c5cf0be929ae2838a5f97862b745e24a5586aa12ea3a6c99f105a297a328c0f90ca22952185c74d06151c7e38f830a8e9f1d343a744778e3e1d3a176c47705d91d5e535875695a329ac6894acb94d6344216cc2d9159502460488aca950f30ec5434ac9979e2b220b3c167133d2b361a08ad095470d9441883331326023c4ca4a0f96e22672504cacd133d1ede56f899e814302844ca46d7908a1b5a2c0c581132d1846308899e8e171edc38546ed838a2a8a0dcc1b9132d12fe217842b085212fc23d464b820228222adc0f30dd90de61bc855a89bf211c50741a58c96211c2cb84de822b044c08a40499616267a014c02901c20694017804897031e643cf839d049220fc29f86f30d4624d421d43ad875a2682582c99510ba2c144d74b7f8f5a1eac43f43ff81c6039442e840315320ffc1d84b7d932a21744c4464d8c9a151c37b845a93ab1bd44ea4b7b88060352286c50d10710b9669282e496f301bc06845b3858a16ca5bbc54709952c5658a8dbe85cb052c69d82e496eb30ac58e43c392b21bdc1e14b73858a2a525b8c6f70c6a0baa5a4cc1f0b9921b6693886c8dc70e743d286e304912cee0e2822b05c52c5e43f86688c6f165c31b867e9387065444b48638eb234940a58d3b144636a44d08d930a4a2c5a39ac77110c5165628385948e4f288c59d46e38e6a1c9c36643c38b3219f2018c031076625e41e181fb0dc5092e10c822704950e6e4cb8393073605f60bf89c302f929165228ac893bb0f4c3c8465b872a271a2c4c2c50cb503061fb80c0876f0a441db431b8c02307a03fc07f0635158613682fe85bf33546758a6b1a2234943b282b3029633443b88cbd053e0b7c6e48c351b6e27cc4f18bf314462b2469d8bcd0de22f121dbca9907630ec44d0417b82f616242b043b1876e27741d84433932a01d4580851508652b3629f882b0d4521a65ce89971636260239bc75509822ffc6068601184636544d08da91a322fcc4f98c3b150e26ac66a8ceb14d63444692876502962c8461a8dbf1b820b7c45a8407197a27046688d3b19ce288c566443385f6008439f825907a61e4a10dc43308f2086a262c22f0419086e1a2821b0989051e0a387368807268407180e510d20e521fec9951332265c6df8dc107fa22d42018405080e21745a489c7043a270c03589bb0e321a342c4866896df1c8c3cc878096db24bc4d24b6b92b6254c5b34b698bde2c825b3c9a5058a2a425b2c077060116ae6df8dc109aa101c20285aa96032c044ca4701867e1c025b1c8a50e66227a2adc1470ab52d861ac89ce80db26941628ab10f0a072c0364b09934a071454849d380ea08dc4e94acd940a2b344a1c94314012a561ac8a949433068c58445d1861a36da2e7c5cf16462ce42e84561843a1582507c637141d0eb61d98a190759223e0ce888e96bf270469b4869822221a213ec99d013609f25aeccd116952d6e047899496870d645a14b598e3e1d3c5904b579a5a34bc189c31306370c6c4d74b1f999217bc58f4b5583362eba5a9c67315852d4661c8a8684ab0c7412a426f893609041a5826e969f2f345644a93857a2a4a166c2cd1685) (q (ReplayFast.packedGroup 6 0x195c34b87490a5e30341ba834908ee308c28e875f053a2d446648a811356162c3aa81ff19aa350c1048ceb057a340c3ab804b0e6e030c5a7802d1236212426a81f705bd1a4e1ba86968b9f0a6c1b884148aa72ffc5994031932e00c44ce8a1b09a2154c4c9455d9a6e26a418b85cf0bf1154e2a9806d132e10a44d089a515c626322a9c997006226746e88151143610540368b9d0526024414e899917d22fdc2a989a515c626322a9c031185a32d45ff8b9d0526024400586010e9211dc03689a5132e26740a88ae312ce08d450d843f092217bc6648dfd175e2edc6a18209057a15745648a9b05b50ffe1e7845f079a22f2018c9931332154c4cb8a1b13420ffc47e829d132e054450d89a1085226541ac80310e1e0af436d43ff8aa62ffc5ce82930122002c300874900da265c50d8dfd175e2edc6158a9b07fe0b6c65a8ac908ee2fe44d084291ba2286c4ca86930e42191419384148e430d646a189a1085210fc2f78cc9143617942ae870f0db70f3c1e68b428d27023c1ac8d43134210a421f85ef1992286c54a8331058e157438740318136265c10989a1021600c22aec9a107d636543008bff02160ecc48e8b2117d22fca2a9c06d134a193c4c644d1851626121ffc28b085e14f420a86450f1e1b7c22943bf8516299a1d8c9630dce1a4a1d6c06b01b101ce039899285ef066c54e83c284e709ec0a4407f932a023c1ac807e83330a6c5e9407f9342265c10d844708720534214836f132a0ffc4e380710e1e042c1d783b30736062c0c480b080e701b44cb807f134210a41b787a30336259c039819d0336111c21c89a106de10a44cc821b132a023c1ff84d100ee0f0c1bc83ac80e70b144cb806d00fe2684214836f0f46066c4b38199031e05344cc863504e60de459f849f13320a6c3f2870f0dbe01cc36d81e907ee0bda139c06d033a066c4cb807f134210a41b784410f4637442248272875b01bc38742f78d222b32176cbd5132d09ce4cb89990c022e74149809117d22fdc5ff8c0d184624fc005874705160a6c14e8cb50e9e2a6c1958b4f04e609ec10982ec84e717bc6648c2b04e616b446a807715e50bb604d8a4884e72fa46a189991bfe1cdc6814197846a1572065c6270c0902fe1e98baa8103023c47f406d932e01fc4d0836f00da267447e829d053605445e9899280db264c162806d140e2d12036c3bf00fe26841b7899911c2020405f8b3f132e2654047873d134210a44cc863515861d7c14d829d00da1f942a989510b1e225c45a8183032e0eb45e4810b0f0902fe4dc83c30dee18d42a283d3177a2e9c49488d9154628ac288881a810301fc4d0899704360dbc214899911c218d406587ed125e2a141d889db13ea11c40858081017e256c5de86f70b3228942dd867b132a1f4446a858b00ee023c1ff870f01b2093c28a8ada8197265c03f89a106de10a44cc821b077e37446d488e11b2a032c24f8995011e0d645e780750dae2b0c03d8a090ebe0a6c14e806d16520f4c12c858f072a008425480d9046a06545c140cb933218d42f78cc9132e086c6a18b9d05262ebc5db809100162fa45fb874717fe180437b8599181a308c4ca808f06b22dcc561845310620cf414d829d196a340c479874f16362a6c16d8ac917e6032c07e883712c213545b58dff1581032e2f78cc9165a26643008b9d052602445f48bf717fe3034611800b0e8e1d3c3aa84c1119634645d78bb7132e2a6c16d8ac917e627cc54389ab19aa33ac5658d250eca052c39085c10b9a32f46688b4b1a1a1c1c6908a23141a278c5008db71b3a1ddc4a38db30e3611fc17682f7096e16c46e28dc709aa26ec48d893912f209cc0658c2b0446139259fc7ed125e276a56dcadb0fa92ca603a807b0f2610cc28a80cb16f52b06590827b185526e637b86351725030657b83d311b214441ce839f0d461c4406049299726154e57b83d3174112463af8414877f264c6e8807f1342265c10d82c5087a10d41b783bf132a023c03a835916e62b0c19e87e5076e12441128b7c877f01fc4d0836f132e10a44cc82c5077e10fc4708995011e2dcc56188310ebe103c14d829d17a618d437b855317262bdc59f839e8aa701fc4d0899708520dbc28f843d043626540478ac3081e10d45b9833d076e08640d983591a0610fc2f78cc908a632d44cc8601173a0a4c0488be917ee2ffc6068c23175e2edc0da8b4f17e627cc54389ab19aa33ac565800b0e8e1d3c3aa84c105360a745e982c50936350c6ca8d191a4a1d940a58d3b1446278c596827f05b6141c2e085cd197a33445a58d0d1a4234dc5008d9d07ca37fc1e789b88367265c57081b312510efe3f6892f077d01fe5608bc100fe154a58bcacb16512b062068389070e2d4c4ca407f889223844cc807f13261cf449e8995046e2dcc1ac8b010c5614543fa843080ff264c4cc893d088e10e403f48c38f3e23643c8c1210f011b5e1628bcc8d671c3c36f86da80ff0b1424f8995046e01d45b9835913120c041a2862b01c601fa2a9c993178211042a988e1172d154e1628bd71a322664300893d17d22ffc4cb8bc108822ad465a8dd1089217bc664893f029a350c39488e1173a1d7c14d829d0dae2f4c31a8b1b15360cac4ca8b2d05de2d3c5b98507106218ac3198ac102d214ec2a98dff1086254c4e48abd15b2258c4b283d303ca) (ReplayFast.packedGroup 6 0x9fc16d8ac917e627cc58e8cbd19a22d2c5688d250eca1c1c511833f140a280402482a10aa6141c3be891b11ee1c1204fc99d039e027c41d42a1999217bc0ef40458a4a26643008bff181a308c5a889ab17d2238c2cc8da915922fcc4f98b1d197a16bc66b87510eae0ffc4ad8d1913321bfc15082b305f601142eb80770aa61a141fd850687ff26643008bff181a308c5a889ab17d22fcc4f98b1d197a16bc66b87510eae149468c85991b5219ec34187e314e2050c29782b30bae1ccc535855287f71a3456e43b9932a02544ce89a3132e2ba414d829d17a6264a0fbccc90bde1d5466a8ceb0eae1d640a58b1683c3254c2cc845f130e13840b9c14302e502564ce80950e96264a04ac031059202544568992812b00c44d287c111c237443dc8d19007e254c6fe899703ee17bc6648cb5006226944708dd10f72346401f89531bfa16644cb890b03c2025411a8967132507de2ab83d503ee08d44b3899283ef1d742f78cc9196a26644c380950b162aba04ac9990c022ffc5ce829301222fa45fb8c0d1846002c3a48c2d16a20c2c3aa89ab19aa33ac3ab8d430b322ebc5db89d912362d3c5f989f3163a32f46688b4b15a234943b2870714460cfc5028a01009217e42fa85530a0e2a6c16d403f807e286c0fb899705162e7c29e8993001a02541dc433b85160ce20fbc43f132a0ffc018803f05a6286c0fb863d093611a20fbc03103ee1bdc473899906761eec274433b8bde332465a83fb185626643008bff173a0a4c0488be917ee30346118b51135633546758baf176e2a6c16d8ac917e627cc58e8cbd19a22d2c568800b0e9211dc3aa875707fe37fc4cb8d191a4a1d94383833b006200fc16983ff07f630ac0fb8997081e37442ae8bbd132515761ac82d309361bdc2ae856a8677365417a8d031a1a3484104833b13c6350c5008d9d1ba20f92274c1f31012201c2748976881f053c207878f16a515ae50d849b08e237fc39487ed06b2126c68c8d430bde332465a8bff173a0a4c048800b133218043a484770eaa2fa45fb8c0d18462d444d58cd519d61d5c21e8435175e2edc4cb8993011e0d445b985e5153620c4681840905b62b2c5648d2517e61d944f98b1d197a33445a58d0d0e0e34845118209067e280418683e5079e367417f8d9312e60ea454c83d3043217f40bc455d93321634345868500ee0bec1e743fb87f626521a8c33d06a20cca1fdc3ff006200fc169849b07f6073c0e684d78e1e2ba21ffc031007e0b4c0fb86f70f7224544ca835907fd1146228856a88030cf4148403f934a00c40fb87b90c9e0b2437b803e85bf1f044c7870d144107de01881f705be2454169863d09360fee50d846885bf07dc4d2863b133107de4c981f7133a026c4cb86e9039e07343878ac3132907ce4008809100a201c0f987968413157469b810901fe23da0fbc031134a264c16487b9132e259c11a803e83e7162c4fd81f28103141c2a9406d97e627ca01fc8d507fd00c64cb8031007e25642cc806d11c226940fb86f70c9e0fec32685bb145e01dc0a18995134210a416f84e104f229cc10482490a2a044400283590102264a16fc5c50faa0f5426b42098b3225642708a7302e609241ba8aeb076507de4d288e115c6265c4ce8151134a16644ac8a2f1342265421480a9133207dc1ba83491326202c3af8967042608d44d9858b07be2364289840081830af434f403f887e00c403689a51436239c16f803f13262eec3278997134210a456a851f12aa266406082090921030637b883f13720f4c46c89950a22092400283950181168e1ce8625054d15ce4dc8b81174a0e7a104c645177903064dc80c0807f265c16f89a1085201b44d28a1b133a054447e849115c6264c4b3827d046a082401f870f02160ecc1e242df887e00c40368a1b11ce0b7c2048997132626944aa899903ee21342d186f7177615cc4bb853b0fd20c7a2d1c84d1332264c4ce8967150608d42b989770a761fa418f42df932e264c4d2892b12aa26640fb863b109a168c37b8bbb129e26e416f875f092225dc0aa814f0a760af45e845a3932e26744b3815109a2084c11a8415092209f441f820903e62e4c14d829d007e29441e982410f26012c2888179162600b442c88668ae7266431d8b9312aa07cc41a82df933218ec4aa883f07a61ca449581f311b20d94288851304920e74589870d151e216c45b88590a760a2c2d1857283ff193c34b41f7934a18ec53f41f397262efa0cfc359011e0cca0b9c89d03c205cc1244031932601b44d2899703ee193c4c689a108521a4c36d8cb5132e238403689a5006207dc327898d134210a40ff81f312c6259432789530b761bdc2cc83fb02861b3c27089110c162494124819f10a2214c03082df0a2d07ce6158b9d1a86269432789530b761bdc2cc83fb028626346e88dfd05262ebc5db8bff0122002c4cc8be9125e18044b08bf70d2e1d24297837508ee147466481f305b62b2439b8d028db7114c145809501322ab2349c40f0c8a2cdc2f242df82661d320ffc9a50c9e254c56a865683ef265c4ce806d134a00c44a988e115c626640fb892f0d2613420fbccb5132e26944ce815101362b8c4c689a1085236544a98599042626cc4b3823508be050c13e8c2d1ba236a46fe8d19173a0a4c5d78bb717fe0244005899917d224bc300896117ee))) (q (ReplayFast.packedGroup 6 0x2a6c1958b4f17e627cc6e884491b5237f4129429f98562d444d58cd5053e266461589a50f7e1f0432789530dee16643ea89870d1a162c154884305be279444e875d09f6217c42442a9933226943dc8a9b0c022ffc5ce829301222fa45fb8c0d1846002c3a48cb50e9e33242f78d431bfa37444cb893f06562d3c39b8d02853f26846c9852501022c744f98bf3169e2a6c195427d8a1e20e2129c9970426005c04d8cc9196a2e74149809117ee30346118a87135633546a1800b0e921d3c2f78755132a2cb41ac822f119625e44348b150b821734040417f933200042248997134a238404a864f12a624bc34b837513da25b44d0842906920a740bf899304a60af408583af0766063c1cd4253934a193c4cc8953125e1a5c1ba8491132a0d6432b8963129e023c144857282ff269447080950c9e082400084410892254c4cc892f0d2e265c6d489ed12da26842148a9b1b2a350c6e88dfd1a32094c6158997000224fc04a8209089211046d489a512a62664497864f0d2e27b44b689a108520d2414e8d950c022ffc5ce829301222fa45fb8c0d1846002c3a48cb50e9e33242f787551ba2111c6fe8a9b11aa0cac5a78bf313e62a1c4d58cd519d61d5c4c98213053e0af4085818f02fd094e1ba8491133218045ff8b9d052602445f48bf7181a308c0058749196a1d3c4cb893f06562d3c5f980311b7e370420288b504fa094c29f868d0e322b3214fc9970852350c109809b0f0e005c1998d0315c20d1456587591a4a052c69d8a2313c636dc3bb829f07fa372213ec9990c022ffc5ce829301222fa45fb8c0d1846002c3a48cb50e9e0cac5a78bf30062370426a8875017d08264cc89a5125e0254327800113da254c14587130d2e0b244c98343152a26520f9c99316360bba0cdc99d042609f404d863d1365005e00c801683330a740cc4017802e006c49840ab99d61d5a04ac001132e066c4b38992810332d42f78cbd19d61d5c58f40499a3232d40248adf17121d8a024ccb515be0a8456880491a4a1c1c393403199922ffc65a8b6880030004018863513310116215842f007f1ca43bd4031932e00044ce81510c7a09f44c94001808a025437b803f11c600c400087c103e50006040828b132e00044d08429134a0dbc20a86931325020600080451ba2350c04a86f7007e238c2cc8031173a0a4c5d78bb717fe02440058cb5010219343e0813b1bfe245c34282c9055230ac4cc8be91a0618043468a9b17ee264c3a4852f05b622b423b8ac919921cda040c0310592020445689928103011401f88e3166e00c41648cb517fe2e7414980910016265c04a86f7000226840f989a508520dbc4cc86010e922fa45fb8c0d18461d3c6ff8d9504f214542708dd11a862ebc5db8cc909d217bc3aa8d19132a2cb413f82db15922fcc4f98a87135633546758757010230ac0a88ae90152173c14e827b0156264a0f9c27903c2144c1ea4001808a00fc4718031012a1bdc59b81f3134a0b4c000828b0bca264a000c031007e238c04a86f7077201140f989a505a600041548c2b041222b44c942098bde0822000c031007e238c04a86f7008a07cc4d282d300021bdc0f989a505a622b44c9400191c61bdc0f982790a2626543d882f512b616644718b850bde26944cc8209092630ac1228ae90002103414e8974877316644ac845b100629c20f9c84303c1011604a80310b8a170c4c789a5008a0efc1c383890b662652022c0950b8a00c42e1898f134a0d9c2e38d43007e2e745d78997196a0fec61583ff132e0fec61585c50b86263c4d282d306ce171c0f9813b0dee16643428cb5134a37fc6e88d43173a0a4c5d78bb717fe0244005899713322fa430084af0d1a2fdc3a4852f08ee08241aa8a9b05b601141dc8d9287ff2684214836f0a3a26645f48bff0526024400586010e9211dc2f78bf7199237fc6e88bb71a061cdc56482db165a09fa1dcc36f1015082665a8bff173a0a4c048800b133218043a4847717d22fdc6a18baf176e265c664820915360b6a104c60117fe30346118b5113561d4c66a8ceb0eae34646ff8dd115922fcc4f98b1d197a33446818b4b159634346928d210eca1c1c104872683e7266449e859911c617143d887d5035e226c45188a70e12255c4a48729077207cc37086e70a7e19742cf856487f717142e1898f134a0b4c47185990d6a0aa43ea81bf035e27dc1fd89a508520dbc5488bb90fa10fee4d083b99332166447187d5037e06bc44d893d114e18c40f942a9934a1bdc2cc824f027619ec4ad82a9134a103438781cd08d10aa6574899483e717142e1898f134a0b4c47187d50f6206f40d7889b0f4a02fc4568992815726544d089a50dee1664237846908f2256c24c85bb0cf6215c03b800508060362040ccb51682020204ac1f3006202544cb82d3133a02ac59b82a885eb166427081738cf605cc34142b38a96136c3e541f383e6281c018809505a6221c4c941f3932e267401f88e3077226540548b2d133200c404a8baf15d21d7c14d829d1ba207cc13d8d1910760acc11a8dff12260782040c5ef19d633246688b4b15a234943b2870705ea32d46d48a23163e28146df8dc1140222cc20280491646020415042b3996a30b45ff8b9d0526024400589990c021d2423b85ef19921d545f48bf7181a308c5a889ab19aa33ac3ab8d43176e) (q (ReplayFast.packedGroup 6 0x265a05fc0fd017d030600680c0877b0ef44cc485b8ebe0cb220cc429083117a616485e890b31eec5bb40c5818a269242acbb31341213657b899e89872e2c4d243b1876226721c2c3850392269a1f6c3ed1339116e26189a48733170c1cc435f945a1a0a15ac23505690a5e467845a806f0a5c01b42ed8f7e0bb200fc34706bd007600f801d036120ee25382fc8cdf19bc4ca48399616265240dc429083512562528495034d1c162bc8704901314ec039872b04d5201e20989e90839201631e87ed11f611aa34ec9a1108624b434e459d92b61672401c933126e26c2400c94d057d1f46395847a8f9f0a6c14e88ec8a6b0d9429a83328f9b05344cb46958c8624b434a467791da19da3e5c295158d1eb611588ed040507b61ca81ed10b90fb61f68a4305d51eae46489970f8e1cda3c7c643125a1a5a3c3ca31048107fe4d2895303fd1dde4d282c516111db643f86350f5115ce2b98998851b2334146473788561052393cb4f0c322912390c1510b8e26721a9ca4f082906961b781a5134103964ca80e506a6035a32ac8df14e10e6632a83988e072674321870286370c6c58e47058dca1baa380cd3914011bfe32189b48dd726fc4cc4027804e091a2e6c5850ed90eb6482899481bf265406f83ac85d3190c122870d0afa224a147c5cd0f560a3a023c9990cce2dfc1744043808e010c18046db97e6303c48c46b591be2e5a183c4a7060d154615e894a86372a6c3a18bb7169e2fd42a8831b13311aa61bf837d0dbd1a6e50c8996883310ac20c46998592023c1a185e88d27265c2db82b88ce70fdc351413f827e057c351431390620792003c821062620a40034665857a179232bc57d115114ae295869b03060eea040ccc9143e0202194c99506b21c3c1948071138d0cde16485e9066e0a6c339462d932a037c583417d82fa265a0bfc18b02fd18961ba836f0d2d17e668c8b1e85e7265459688cb05e517d61b48441083505060a0853687d332d41504347868e264a0d8c1b10c32265a15ac07701a10a464cc892d0cc909863ce88dd0f25089e16e826081db26541f48291005e089c07682b48bd30d6419945538aa626822e6c87f0f5a0a3a01fc8c9007d172e1ea8a628b6715fc33642e3845e0b8a2d7c4c10eb115ee11e800886ef0ddc124445b8dd6116a2b9c53b0b9515ae11088548abb1f1430645498a7e19b2283c94d0c1d0c662ae83190a92141c53e837302ba0af2283c9a5134224ac28389988633157414a84490632104c0ac82bc8abb264c14a88868aab24bc1cf43ff902e0ffa2a9c93d0a0d152616288ad132514f64cc857f0bd20644334451d8afe0ef2283c9a11192294a172c9a50c8624bc17244fb934223242bd884d083113a60ad841e88b720bc22d43ff90260e7428083fe89b726943218a3a897728045988d3688b7258c493869884c309844d8443f873e0e74354431782ba0c5a207c62d054d10264bd8b4e8073265401c823706c1100e6e8871a87ff146c2aa43fd852a21820d5c1ab02890fee24c89ae8773053454642e785ce2c721b0c99506c22c021d7c44906320c5c209439b932a05740ac82410ce62de218bc15904810bbe164888685db21443ad42e58cae296c2a44069932a037c03442df932a023c4ca823700ea0aa61ac8020853f2694421867484fb307c54342538f9a34bc681875915960b92125c7d5141d082644f8a39113507de4d58b8e82f7069c125408199aa020204ac995045e0282040cd19010101fe03b87a880930cf41a683328003025403980010812264c16985e506b22652000c17b1bfe000404a807303ee264c000844913da02541b784151ba205ec6ff88e1088201fc54f85cf053a2c6c6a1804880ff00044f6809506de1054000807f012907de4c989a10882374422482d311c2350c0fb840d070e0e2436f832f06862c6c4cb8995011601220fbc4411ba211244f6899711c2105455a829b053a2c6c024c5ef199226643008bff173a0a4c0488be917ee3034611800b0e9232d43a78755132e24fc54d832b169e2fcc4f98a87135633546758757132a2cb44658273130230ac2a98b1d197e2e5c024417b812a01cc169817b0812264c46a85e482f70254039800102f6000422489ed012a0dbc4cc860117fe2e74149809117d22fdc6068c2300161d244cb893f00e61ee454d832b169e2fcc4f98a87061633242f787551a32350c2238439088237442e78a9f082a32d414e89ab19aa33ac3ab89931636086c1768759132a0bbc13985071856340c104417b9326374448989070882112447089a1157a1ca46c989990c022ffc5ce829301222fa45fb8c0d1846002c3a48997127e295c4f687b915360cac5a78bf313e62a1c1858d191a86094c65a89ab132a2dcc1ac88cb011e20c425d8b1b1a061d7c14d829d04e630ac596898103ee34bc49c831711ee1f3c38c879f005605ea129cab508a60e1c1c486de84132b2c6928d3b0e0105fe0c482b4812b26643008bff173a0a4c0488be917ee3034611800b0e92082465a874f134a238404a8dfd132e000449f8441089236a466485ef1ba21d546a1817f0f72346414f817f00021104470809504a626943e08953133224bc32788430cea1b3c35d86d109be18c44c7897704fa2b62129c9a1132626944cc8001088208240bf87b91a3236543008bff173a2fa44cb893f13da) (ReplayFast.packedGroup 6 0x193c12884df0afa1c3c3c289930d62016a3adc7c702521f0a030c8df00c11c2e49389c7046a1f6a0b3c999133e265c37285b71416059c15c88648e0b1f1c3e144d3805e134a266c99f04b20064124825509991a7616282de89171c144cc4485927a2b921c0c0ff01f61bdc2cc8506864f10a40a6841a862325d44d2426788fa1bdc434425f87ee09ac4cc41bd934224b4421869d049229343254083908a1c2c0de875a801f053c089804b0216266440c842b0aa6106c1c0814f0226042c3d588190856012c145872907ea0a543af8999127a00540078011090a20c4193825f1186099c24588dd06221ee405e808291bb264c1cf83450c96210c0418a32890b26545b98992870301cc00087b90701020e242808308d120664cc893d0e5219e23d5c1130216266449e801500221ca43d586788f1b23743c645638a7e1a3440c8562907b20f40f247d3849e1c3a0c3c9a5058a11c20c2c4410fa503460c3818501a1171e2e3841a919b09142bc88cc937f269431d8291131919562cc8654937700540078011134a14cc47c49b58c7e0fba4d7c37b08e52026404899e934f004c0088a12930b1d7c14a87b293031cac3c047258e4a1b34412899e8f670f4c1eb88df0a221eca4bfc14d07f5259e6c98d9d07c921564d0892b10a9107e145841e926f0f544d2493394d228d45054465932e03cc07788c909fa1192498c21d0dca1412494c28b12fd249e4ca835901ad0f762c983dc89b734b44108d2e88d726943dc84da86230b4c3dc846a837706ec188452d933e14b4039423b84760022296c72b0a590d260a6834908522684421428386860a0c550491d86b20b0c196491b86060bfc03b895b0cf51fc65d7861912091b4e5f486da82f3268402e8179138a1b4a152c515054a10c2142c779050910f621a843d135d147e4d083690a3d11761ba895b08ba116a3a9cabf134119064cc86410fe11bfe42186fe8ea31d443a98abb19a923fe47f899483b307540ec80d091ff2a6c522891b132626645f48bf311fe2472492c95b0b752476047870f15850b6e54d82da9237003c00a806c92330a6c14e806c922f0b1453049118e1e1792036c27b00da2dd2182c07900fa0c12036c77900d924165db8b4e913f2d44543889f185523fe0e781cb13e62dd2170c99505c2271a47dc2c5179d19e633c89a088030d142004225932a0d644fc4219844a2df20d9c99716ae08640d948f9934a1de41c048ef981a308a473c58d14c9238e66485ef16b918a65e18bc50c4618a44d845078b6e141a207ccb51356364c66485ef19aa1d5420744b98972269227ac9a508d2166427a48dd824e1e5a46ac84316c5233e12488570a8a1a1a431c9990c8615da207cceb10c50fd6470841a87b7026c4c9425787b6103a02cc25700b10fbe4cc86e50ae50b8617083ef07ea2172466c84f15d922f62c28464916f2aa430047d386d2106a323c75f063d12e624d84b882871a0c0a1867a88f7056c53e429193262324421892d0b0a1ca443888b7068e1efc1a187d30aca11ec27e85010c8e1e940b58290916f0b244c98a9513291f4e39488c90a7e1f4c3d2850108f522ce27e803e915322d45ca48118a8a206440848a392b21cf444b489f838a01b64cc8be900d90db64d0810b06da0eca44ec22b1601081e11a86f7040d226e21588e10835224e4ad85990cf9221e41f83d290d3162c34140b1805e02c2139c27301170a7404546b98d722b0a433c7ed11f211c2430c75f09d9173646485cc901f1ae44d247c9885217d2393c439088e26ba2d4c3fb0836238444a438987120ed2129c993013a094c2d489948d8f166428346c1852a295235cc37b05360a7413d84c28b532b0c5dc814884a71b1c35c809d0d821b440a889a51bfa350c2d489a11b2a10a43e483750692214c3af829b053a0a541458dd10bea106c6648cb513262c6c6d48995165a17bc46587a7153608bc5ff874313322fa4300809102ae25843a2874917ee1c9c36d8bf30e9e27cc3aa8a8713563354675875704a626944b088e1052a1d7c52d809d107e1cf41e9879706ca0bda129cd1906b225e44cf82e514ae18c42f48831131e0f4c537811904a61e023e4c6d10cea267a3e1c2410cc22b122d4c9a510861b444a985a9133113e6164898d133d09c639f827081b713e428780da8edf25dc47745cd8b9a2682374c99d11da168236fc3751086203c4d045e38a2613ba281c5bf0f8513d64ad849b14e111964cb87c50bc50ade1e982b70491118e37b84f487f711041bd841a87730dfc2094337933e13cc09f850284ef0a2c1dc427586ae00220d0c48f07f5045e4cb8111034205f208ac76f1302265a060c99f01f604041ce87b90d4900ee4ca8389070e1b7c56183890e1e00ec1c386df06de2684495846508c62a540608bca80770e241c386df06de0dec232845d08c61ee44568117049a14cc430803b1332154c4ca833706b204545a9411787120e1c36f836f08ca263c27d89970f921ba208ac2750822102c05c80bb04ee01740bc81170229218606089948f930dbc4d0849313310a8e1b282a308610b6616c8bc301220a4c5ce8b9b13de2f12156c7a105591eb616487c88acf02742b342d7932600b416b452b825e14aa189c34306250ffe1ff899685ef067417b443f887e267a2e5c7ad13390c6e07885ca86130c2418d453d8a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x32614282a30e8e01ac0644157813e055a21acced15950f766768ad0865f33b43ab432b99d62b4218dca1f19ad0c064d5875085eb26ac66b42d985b22fda152c2d917f1002e16c800a812302445fb42a381222fe2142c0910015045608a85c084ff04545fa427595360caa134ca9b0e85098e13f832a848710ac470841c823f232408f40bd8b6e02f2119c9d1123508b614289a484472be44664215893e23ea07cc0f90edd082e242899e840b073c4d342038d2a26920fec2c509f107ee2e689a083eb22744ca41e9893e224a0eec78f134902fe07d80be834b15142b1413d91c20a92092c63910b1047e2c287a50e5224f4438411d908607fa07ac9970dca22f2069c35913a5033e4c781fe81932d4438f409f84fe1d0a035cbff0c0223ba031c63501ea16f42bc831a8087265459688cb02ad00fe18c87cc802700fc4ca8013122a243c3e087bf0086018c3ea899500c60a7414d8993011e1bdc0358151041901ae4ca806305d606a2031c99d013e02a41e8870e808726541ac82c90bca264a020c99500d6010c069403f807e267411a8915121e010417581a8808300fc4ce87c10f7e1f5201fc99500262ba401f815105360a745e98992807f1f044ca822f0f7e1f540fe81fb05921ee41ac80a906660d1c115858915d21d7c1198223046a004c4838915132601241a2803b023a0b243dc899506b202a419987bf0f8224544898907007e08d42c4822b045e2ba41a381f513260d14024829b0faa07ec119822311c2000417a872b093610d421e89af060a2a6404b826313420c044cc826900ee01c406780c91442018c340898f0082162c27f411d883610ac21484230a6212fc4d081a1089e1ca42398783012e1e644cc830110ae01dc4fe405b834e05f201fc993122a1f043df8913002600fc02d899d16b6114c0d284fb085226541ac80a30ace266424585790dca1f6453b88be80b713ec01d88fd02a206643e283dd133100fe0098915121e1f043df898f049a047401f811d131e004c08f8124807f00fc4c9809b0426054414d819904f61f14102899500b500fe08e898f00261f04164899301362acc197834712ee13f401f803b11fa2682092c21d049a05444ca8ae904160a6c13d411f8dca266208ec915121e260c4cc40138026265c48985b507ba2662057c96f0249005605189948027265c48a890f0f821efc0ee8993002a058400981cf09ae2652009c01502c2265c009874b0592263c3e0897709ee02bc08f84fd122a295c08e835913290476196813d16de26543c283f7068204720eec9990b5104764cc88571266237a00ac0130592263c3e0824312ee13dc057803b023a047c4cb84fd122a295c0ee82c9015e012401d874b0486265c48a8a57043a084410a899915ce00540e781cd12221c3c4a28365090227720eec1e9039e0734488870f128a081c1b2848103b907a627381a8802b265c4cc8291134202bc4838913122a295c164896f002a238421e81a9040608d40f0822b132900564cc841b051a279c4ae884903420d5c32f83d3046a08b44b440138592263c3e0897709ee02bc024803b023a265c27e824d1226056c0098211042a266414889a1002a0a6c13d896f0e4e106c4f3895d0ad6068413a401582b601243a585e5088a1e8c3fb831f06ae257447082a3068e25bc39f877b039e07340f4401382b609342f58013002a135c4ca45eb85c6265227bc4f7132d090e12189928b5326740d489cc8b2f29b44cb457d91be282a2b4c7e512bd159e3af85e5148e10522a5c14f148e2442228c8df14d20aec12441919332265c372857f0cd206442f543798de61db2121c2c5115907a639587868353016c4ca4167821605f209ec3470665016e02d899e824b1c9c4ae841a8013111c00440a390622dcc4c9405b80b6028c09c85ac81472664497864f013a2b0c16283590ebe0a2c19983470146047c08c811d16de04944a280bc824b0d6404e80a313260b14199834702320bb407880610076047408f8997097e05341fa8997137a1bdc2cc860f138e06a457e40bd91be1bdc36340a392a6016c04e89990d822b0c3af80a30f72193c4a985bb0b5a1a342a584510acd028e17682450b2e26641ea892f0c9e272c35f86b70fc625c433e87b3101a152c12185690acd016e4cc8075093e027456182c506b20a6c3f28333068e0bb402d809d15860bb424f88fb058a0d6419987e5133201d44a9836f014603d412888530b2e1b143c28997085202f40a685a8817b237c37b87d504f2145406c80b31325028e1b7809d15861f9414582ed058a0d641998347093e23ec14d875f053a266449780750c9e254c4c980a3058a02743608ac305da264c1a8835906661f9424f836f08e602f44b5834711f60a6c3af829d133224bc03a864f12a6244c0928359049e1a7c1ea80b3023e047438541258482049429d813903c6237c37b85990d0e1a3405f8856824b264c1ac8075013a0f5408f811d0e16038c0308317020a1c9c1d0841a8147028c11b883901661e141bc81251262265a092c999024a04140f481130d22218a051c06111be1664127813d02ce22543ad824080b726842a9899700b6264c1a8803b068a11cc05182ed07ee02cc3db89c70f820182051c69f0f0a1f1c2be824500c2046411b8839024a12fc0f480e30836028c393457d8a7604f43db405b9332) (q (ReplayFast.packedGroup 6 0x534430810f02ae30ac1ae82850e8e0c2c18080ab1a862ffc6e8841f0bfe1d840a589930e5215e449e8be90c0226544658b2d1636340c6868d2703ce1ca449e8013002a028c0fc41e79bfe113c1f48aa9022a2e7437285850146079c1de441f8e5224f46c98423085a26540478d430a2a34645b98359002a028c6928d0305ce1d943838d0d01d2052c5118d2116ae278c69b8a0112ce37fc00981f8861f265c4cf88c90b0a1b940478729040b18f416283590146216c53b878283f31a4c386883c82af07340fc815b045e081425f41218cd20ad4063411f932a0d0c5b9405b86f6107a022c045132614540694045933e1ca44c98635008a049c0908995014607f4047833b06b21642022c635133e24f42ee8993061e297466480450c6a07f46a18d190bde18045ff899f0e5224f46d48b1b04d224fc0a68d03132a2cb402188cb011e0cec1ac8b73014605241a88b4f196a216c1a28c2b05460324035875502ae130454b8b8d1a4a1d9425b836f08522dac4b788df02d2016c1f78945023e22cc3d8405b96ce11bc24c805a8bbb265c372858508ca0fbc4a283a88b23216c3c043a98f62047a0b4c013108605a456c405b8752016a25bccb5199234642928d930aa6052c5ce877104fe187465e8cd11696343453d8d211446278c6db8dc904ee37146d98d9d140234dc47b85f30b210fee00985890d260912187c0450d6909de2ee847f096e2e62091c6e10de61a2436c410f88560fea022c045132e161437284651192048c4cf893d06f6264c31a84c300261a4c386886f128a0c3a022c99f0e52110413b897f08560dec403875f064e24f44c984c300261a4c00a870d107a028c4ca4015821e00540224579824e15e2336c53b0d2a205433646958a761eec3514693933e14ec5e3441f829a107a340c29d0f2916ce07e81090b6519f64d2895114fd00fe01f8a7c81a7034c4ca45fb8bf6237c28881728b2b1654245467b976e0b4a334c9590fc5196e43f835e82df05bc4e146558c862692326c9a5125e190c3dc8951145e116c4d08375084d18e613f897b1679003e00781048bc3144c5d1421f9722087a2a1c68d0a861ea22aacb4b07b9125e4cf87b90aa90d7624b835d0af50c6e65e831a886b2cf42ca4123824604842f0436b89360dac238431b863610d2315c9a5131e0b9227dcb3909f5175e45882488b630dbc46944d3934a126c1bd8470840726944218202896f12dc6e885b0872b03f4080810903790a7e6ff81a91bf901f637c86f315fd01e64cc86350d2219a200dc07900fa175a00cc01b003226541ca808f09a509be421826f053d155e2ab80131245183e1b7837b164a26822f5c99506b22c0206cc5ff1a32348206ac0d5136e03622aac555133d045e4cb8429022d0bfe0d082fe83772f0c5e281b5037606c22f1c06b17d61b6a17accbd05e9175e17e8a11060517364ca83590cb517062e089968b9316dc58745c18dca1a4a2dec42b0be916a60e786aa8b470d1c198458985da267a2c0ccbf0bad15e6090877e8aef266449687670aee22bc124456b84f6262a233c95308cd159e4ce86430fcd158e4a98654806f0c6401b89968ac32674046890289670dbc259454d91be2a9a1f0c44107c1151e2a68721132d055e465815705a62d4413e889f185630240a48b9b04fd107e217841e8a4709d43f88b9c888b2ebc2224435971a10d427fcabb19a113ee5a4894089f3172437544e9852a11242744035806a026c4c94035932a0d5403a87ef006a08941aa829506620cb415e86dd016e264a27bc9a5093e1dda276c5230d9912fe38784ec89671c3c47e40b1932a03840584137912e22a45674133826e04cc20b427584ea2d3c56489f105b5122e4cc862f0c010ee63f6892d08d90e1631a89828397229c3d2839d0a7e072a18ac53d0fd60c3e12487a515e90b4e5a7897b04c50a1e464828684df24ac00989c884cf1c642b0822d8e320c3c18a81a68397267c49e86a4814f205c26285a2809f210c02780a7101e2672053c04f053a210c1ba829b014e23e44d284c30c7a266416282950ebe072c03b8889111622144418a59017e099c2dd836510ae162c392866a81eb265c46480f4814f072c2a3804f10862694053899f0e520a741da82d105a6220c44482950ebe02fc14d81cb108a29641ba87b10faa144c2f187930fe609bc356813f09e62c4c3b4876b045a1602137c99f0a8a2c4c4dc8998845b1f1c0078384814f013c3af829505360a7442181cb1112222c441884506ea08b432685450dee1ec43ea85130bc6264c307879304c21fcc41a88330ffe14d41e9862b0c36200c4cf404f908626940e5807706ea013c245899d108e211407784b300c1013e3d8824f0a8e265424d8ac306b2130c16280a704de0bec02783cf077112ce245899d06ea13ac4cc89970b0a1b94232448b908611cc4ca44858cba2532239c0a90d72269211dc3630475113e6c986fd1a7a26a422740f589fa03d2227ca2308e5072e42183750986222c442863d089e267420b8843134a07240e589a5058a1204488899289030d644ca447393c628044b3444f908626940e781cd09ae265220bc6f70cf50f2639b83c9082d0b9e19e8b04847326740d4864f05d5087e59e82e6841f259411c821f041e08fc25986fe84c7098c5a78ac913e22e42222c09f176e2b243f88b9d1721) (ReplayFast.packedGroup 6 0xa143a48993132a232c00189531b52190c6158d431ba201941ac899f125e00fc66485ef00520b240fe82c50c4a36546fe80448053000c018806313262654014899f011e0d6432189530bca0a243af80411216263c27e8b6f0dee166446f85fb0286141a020c993132a000c4cf8031008226fc6ca8dfd06b200fc2f78cc9125e190c0328dd11a8632d43008bff165a027c14287491196254c6d48c2b0c4a011658d8043008a0a8c5ac827f0c722e6c179832716aa26f40ce8af28083000c01886e50c8606a423140318006264c4cf803f0c8601946a18c2b1b52010416482c51bfa2cb404f8b9d04c60a8c4cb893f133e37443008bff050a1d2465a8477131a365401881f31679010668c8993132a000c6818c2b0c022ffc596809f050a1d2465a8477133e00fc2f78cc90eaa13045ce8263054601ac5a88a97171a34943b18997029a045c6e88d431196254c321805b1326000c4ca8a95068a023c1ac80491a32340c615860117fe2cb404f82850e9232d423b899f007e17bc664875509822e7413182a300d62d4454b8b8d1a4a1d8c4cb814d022e10a432180651a86232c6d4836f064e10e42238001036634ec58d8a2304fe0cfc30e8771197a238c6868d211a6e28041868db71b9209dc6e28db31b3a36541d5817d0312010202dcdfd163609fc30e8cbd11c60cac6868a231a420cfc5028a010dee20dc5af4029870a267c615860117fe2cb404f82850e9232d423b8b9d04c60a8c0358b510602264c4cb814d022e10a44ca800312a636a43218d19125e09bc2ab8dd11b2a0dd4428841b101610e42238cc90bde2a5c0558d4300ca0d746818a95171a1c441a28d2503661d8c69d814b1446278c39a8dfd053e004c404824a800726944c9800306762652001c9a5058a267c014855300b6134c4d2847906f611d401483190fda1b9424d86350c620ea41e984411326265418280a300f2067c0478359067a2b0c42d862d01da0a6c53a8865117e10ac2de80030e56056418b8663065201c43f0885d0cd601ec068832109060c8c15582ac80f30e34464841d0ebe29d202dc05b134a264c19d899480b700a402d8553133d016e4d2805b093e32d46d480291bfe264c6158d1906de2fa44cf8d030e8a0c6466485ef1a860b14558810f030e27d42f2847906b20d5c1a68b2b013e02446e887a3085210841c68393074225745cd81eb1b2a36fc1318bf305620ea40eb81d30356270202dc99f185632d43008bff00b62e6c14982850e9211dc5968263054601ac5a88301132a18d46d480291bfe26944c983190aa6028c66485ef152e02ac6a182c5011e0d64032885b17d22fcc30e8cbd00f236546e885f880f3232426788b3023d01964ca8359011e18b46df8dc1162a29bc202840701621a34187823500fd016e4cf8995029a00a437289a51326154c051836f085212445b982c504360cf44fa805b0bb6106c03c8439088e1c9c42e817a80b70ea431a86e514ea03ec081853f0d1a0ef406685d90fa100a64cb89a500ca110402d89a500ca265c0a68029058a26ec06284be821f26943f28ab08053267c1d185ef185632d45ce8293050a2ffc300874908ee33243aa8b2d04c60a8c0358b51152e02ac4ca89a500ca265c0a684091342043c6c9886106f637fc4c98d190e52028c26787830f4200a459a87591a86130c0a588ff1a0632f4471832b1a1a288c69089e31a6e28046e88966881301944cb814d0f910e8e4d28a5d13250c161b1857a82ff2c6c13f40658c02264c0bf89a10a4a364c6e88c2b173a0a4c1428b2d04c60a8c3a38995134a0cec65a847706b2023c16289970116232c6d48dff1a8622b40cf85e505362c6c13f8031107201943bc80b3175105fe4ca8359011e26941628997029a0dbc214821b0b620c9c4fa8439088e21744e3817f00e205f4085870e83471e643978792831b052c20485ef169502864ca8359085205340c7818d09ba106c050829d0cc10026252800883431b5443f40418346062c0d0804106090cae68c832a871b0e8c1c6847086571c1c1958d2487bb34643b18d251a060c6a195c32b09fe0f72032c9a5058a127c4ca80d3122e0d6401980650bc9107e45b83e888270f4c5528248881336a468c8d0d0e0e348451189e3140a1cd45008dbf1b8234dc45a840713810fbe1ac8a3c87531b9407e81090a3907e66648bb103f10d7616282c905c90c3e4ca808f0b990c161828718840b03ec07e852e8407267c1ce869483f317bc5c6411d823a26920f3c42f0516114c35488c082d3267c00a89a5125a210c0ff82ed0f8217820abc44106d20c9a093c9a512a6080a08fc93d0dca16141f787eb075101162048274802b264c00a851501a500564ca80451326005422483fd052a11840ab4015932601144ca811f011e079c4cf80150d6a264c394893d0a2a1a0400a8da9008a265408f85ef163609a4596804305a60a8c03582850e8e227c1858cb50602332454b80ab011e350c4658d1916e60b141ac8ac30146340c1a2885b05362e3413d8d2518561d9409384b706de237c1938439088e0b9c4fa895302d1079e4cb86e50b0a23244cf87290409055e5458412824f049c3c84015932601144ca811f061e267c6648993008a265408f8cb5165a2c6c134804305a60dec2758919197a3344151806b113e2a5c2f78b4b07ba11041938d9312fe))) (q (ReplayFast.packedGroup 6 0x21241a3882d09fa17a4122894f0d2e14ec324888310f20d042e981a08083011c4c9800313420f6c22989951a060c645ff8601165a027c1428749196a01245cd826305461b4c3a78d951a8601144658dd11bfa2c6c13f8c0904fa01045a48be902290126017800313420f6c4ca8359064e26f444740479342265c017800302ae36a46e8842909d20f6c4c984530bde32d45ff8601173a0a4c1428749199201146fe8d430c8636544ca8b2d00ca232c1318be905461b4c5f9874f18121d5413e808116922c6c08a4045800626841ed802f008a264c22982c5009224bc321815b132a2ba40cf80a30ebe0a6c14e83a9128a0d14432827b05c623444b782110e4e106a022c2c5000626841ed815b132e011414d829d04f6264c024821b041a08c411080ae808b268447e8002805f268400c8992803b13dc0014019932a000c1ed89a5058a01240ad8ae9033e0a6c14e834505c60c4413d8211093202ba003c35901161992001c01d005e16140018843125a00640038993132a08dc03a808f06b22624072899f0aa60a44143800911020772017c99f132e007400c80070006190c4c9814d108604ac2538441132a034c11b80750946023c1ac803300d200bc1ac837f07961542017c41b005e265403a8237011e249c1ac84a3029a129c220841b085a108c17081ed04da0f82017c419085a044c17081fd05be099c0a2401d933e000c02d89a112c625940228d9500320da421383190bde33240ab8b9b05260a1465a8dd11a86001c0258003132630ac68c8995165a034c11b8075011e0d6401782630a2a0c3c4c480e51a060a8c00e80e700121d1c0238dfd08ee2fa43aa86db17e613045a887590052052c6928d3b1446278c1f28d9d140234dc6908d0d11c632f40f9859480b7011400186e513fd011602289a080970da4253826d07ce0f82022c99702ae0062021c5730aba047a020ccc9196a32f466885ef0eaa130468c802907ba34940c6402f80ea0384017808f06b2037200cc993132a179c00189951326023c4cf892f000e01d411b892701ca034c02086e50c86154c00480191b2a1614421829111921ca414381dd114a21ec43e8193033a13743af83c10aed006600389930082265403a801901a6145411b808f124e039c4cf8003052e01144b2804701ca154c0048dfd0bde32d46818d431b5230ac68c86011636265403a8019011e0d643168b151ba22cb404f82850072332402182d305460ac45f48bf2808f156426d8b350a021e7c29340458006010437289fe8013023c1ac899f01c608dc5b982c5158600ec004834501661f9414d8055062e02ba020c9951326179c00180410c8607f44c98003000e01040238dfd18562cb404f8285173a098c1518747196a11dc6e88997132a023c1ac899f0e52340c3168075046e249c6a18843125a053446580391a32067c018832d051202dc05a875f163609fc2f88b51081e34b4697856f0089011e4cb8995011e0d644cf87290c5a01d411b8927108624b40a6801316e6127c34e86d7058a028c42d8a090a7202dc05a8117008b2e1c0bc4041932e26842148993029a265400380d3011600c416382bd0cc2051c025841b031605f2018c995046e01d404780e5124e265c0a68117033e0b7c1a280b7016a12540c04029996a33242f781f6800f267c0038029008226fa014c993132a000c0188d03185618045ff8b2d013e0a143a485e7196a11dc0038319199217bc3aa84c1011e0d646e88d4312c625940148d19134236540ab8b9b04c60a8c0358b51152e2e346928763029601046fe806305da01140ac815d057a24441968289152a093c038875f0652091406880e101ce13f45e181f308aa2cf430e8cbd11c60cac6868a231a42278c1f28d9d140234dc2ac84db166a17b428d8122808b001c18c802908822684001803109ba1d7c4c989950bce061446885bd0082055c6ca808f06b237446a1896312ca232c596892f0dca190c6158d1900c60114164898f051213f43bd88490fb2011a022c9531bfa340c3008bff013e0a143a48cb508ee33242f7875509822e6c13182a300d62d4454b8b8d1a4a1d8c0a5892f0dca190c34b80450a7616cc47b8d3b1446278c1f28d9d140234dc6908d0d11c632f430e8b1b04fd011644582ed12a624bc372864307aa1f1427e84ab1092162c1e9813f0cfd010600180070dca190c0d4846280630e14003c997029a00a44c981e7133e000c0148997029a1f244d0826f0dee210c39488551a86258c4b28dd1196a2e741498643132630ac68c8995165a232c13182a300d62d44003890f05921f043df8dfd115a2a543ea8d0319921c4426f85ef12ee2a5c4c78b8d1a4a00c46c98d190c022ffc14982850e9232d423b8263054601ac5a8830109821d8c0a586e10bda2c6c69d827f144618744f18cbd12ce238c4a1403188b2261c08c828f0f0100a64c989950bce00a40188553133d00c64cf8b2d013e2e7413182a3005226842928d93185618045ff82850e9232d44c98995119636a4001864304de350c6e881fd115a33242f78007121e37f40bf8b58800f264c00189a106b2190c0fe85e50ebe2a541a288ad04de023c1448049108624b4394864b10aa258c4b28997029a263429c861102d220f401d8b8707a6226c20d85fd0f2610e4223869b0e7e001c17f4029996a18045ff8b2d013e) (q (ReplayFast.packedGroup 6 0x19441883d312ee23a424b4095806e26540478ac3134901f64cb86e50c6a15fc3f1816f0d7a165a01bc003133e001c4d080bd14fa1cf44ca808f12b218d43af8037132e01f43dc892f0dee189401e88df064e1e5c1b2808080fb001c4d08037132e10a405e8995134a0dbc10d8033064e111c5b982c5067a27d442e81a702ce0ca201bc75f133e001c4d080bd14fa2654047800312b218d4372807d125e25944b182ed00c6047c1ac809501fa15fc3f180370cda1afc28a8afa812b0a2c3dc892f109a18d44ac862500c60bb43af83d3024e20cc3fa880d00ca091427e8849118a226c43f809511b226c4113850f0bad049e1e9875f0e7a237c3cb407d8dca0a2c3af899f000e02f44ca800312b218d44d2812b106601f400380bd000604ac41a86e505161d7c4cf8995011e256431a87bd0ffe007c06380850c6220fc3eb893b126a049a03ec2c501462034024808501f61a34318883f034a10fc31b86bf00fa050438e824509fa1152042c28b134229f41e98365134a0dbc019875f132a023c29a801f068a29d445f828d11361cac20d88d9010a02862238515014104ae00389a1134a0dbc372828b0ebe267c00180bd14fa1cf44ca89590c6a028c02481210c6220fc40887d7127624d410081278de6048e21d88be824329d4432889b0f19047e36581250f8902f64ca808f02ba056456b814d132e267c18c8d03000617fc0ac815d132a023c6e880070ebe0a2c387824f01921ee4497806305da213412284fd06b20af40528b6f0a2602f2071c0b1173103266a18d9502b630ac596809f029a2e6c13182a300d62d44064810509820a2c0148761029632d44ca88cb0c022ffc5f48bf30c3a32f44718d0d16e2288c0718d9d14061bf41508aa916360452071cd951342038c4a3871b014e2e6423f877501ca0fac6d4411d9b3a038a08cc39d0492292c3664105999217bc3aa40f9932e14f4513819081ef34dc12d40f5861a1dca076c30d1b7103964f1877281c7278c6dc40dd9a4e34f206bcd250ec503466928d3c8017002c3a440cf850a1d1a066c00b0e8d03166fe872c816b37f43a040b19bfa1cea057cdff0e5902b66ff8740814f37fc39d40a5868e0cca050c9d705cd011e0238998812b08fc1bc408b86ea183a041c1cb133d020617b8002803303ec00c407f8c9a000a006c00d069501e640980a680e30dec2b44069829a1f22032c695133d016e1b589a480a303bc07a404b81ee03e2024c3a913310116252823a808725144324041821e2b0a01bc959024100562608760800f001c4ca400f8e1a1d4a003c003133e001c4d28643145d001e001800f011e08dc01b800701160e240b4853300de015402083fd09dd001e001800f006e0054045899f000e0ed41ac85e4802b00dc007899f011608dc0478003052a005439e80070e1e0ed403780550082237c218404186ca14d405980d6806f267c0018083132e161437284650c7e2324021401d934a2554235400f932a000c31a899f145e003c14a83fd006e0b441678389075d003e00786b50005003e001899f0c6a28bc00a808f06761bdc561863512b220fc334803d0dc61ca43af801d11b220d441988db111a003c463882f025d00f64ac8669110d00764ac8669107e261200cc1030a91003e31a865a800f072400740038032001c1bd89a506d226841ba8003096207ea001c003132e0064003837f06fa2654052822f08820d640228993011618b451b82bd00e219ac4938359132e056c2f283ef08160d1405a822d0b0d001e4ca80031326267c01e8553132e094c4d0801d003200ec04d892f0c860dd4017808b02921e9c02880070482254c33a81ff0ebe093c36786c30d761efc4b8859911be02b4174850d037900f64ca8359007a007400c8993133e000c01d8375008219d4126875d0da219842818515012900f600180191326265c1b98a1702b626541178359000e022c0a4870f057a00f41f78989016a02842c34041925e018c067401d803226941b7801d0aa6267a00ec003003226941c38997132609cc4ca4019803a00642a9899e806310ac20d401d932e000c2688995000602a40178359132e007433787a7132500be14d891c803b0d6400180a9045e00bc00e8843125a190c4cb82530032056c4a981fd0f960fbc19683470ebe0a7414d80310006056c10689928063049c08e86cf0d861aec26f896112e20f4c4cf898f0e5214ac286889b155e06f200ec997000626940ad8995045e2ba4054829d053608344c94019805e267c49e899300060f6c02086cf0d921aec00c801d108600c44cb85851192012a00cc00300821b3c017899f13260f6c0ad84df0032114c02489bf132a0fec051875d1165006600c89928097183418a4049932e10a4193818f00020eac0be4041805e267c1378019132500ce2108439083500be00183db1326010401786d10006056c4ca822501a600cc4cf835d009100c638a87cf11f900be017899f000626841ed89930082056c4ca822501a6145401980310dca012416182bd11da094408286dd022602dc02386470a0501261ac832d033e0a6c05b8676806326540698033132e00c416187a6808f24bc176864904890106020899e808b128432f4041805e011c00189a107b6264c22982970dca0114497864302b6254c03182ed132a01042de88410ebe0ea44a283d314ea) (ReplayFast.packedGroup 6 0x5426c80b701e5012600180491736235c4ca40499a86026c02089a50c76267c497815b000601f42d084d90092070c44c870f063e1cdc3888a74816b265c46b8994802b33242f78cb5000630b414980cf08ee1d540488da90c02340c0208bff00d62d440148015029601fc5118b71165e07244a0407d934211ec66485ef196a000c6168293019e11dc3aa80911b52026c6ca86011a06267c0208bff00d62d440148a97165a01f41318a6f109618bc4a08181165e052c03f8a2316e2036406e40699b52135447b80b48073056c4d080331a8611ec6ca80690bea2e6c2128d03000630b45f482930122210414d829d0dd201ac5a88029019e05a45ff80410bde332465a860102b6265459688cb0ac200e4131821116ae212c00a862f1636052c4a08115165e2aa45b881df144606d20e4cb2d0c5e098c42541b58dfa06d205ac8770169070645388e6836b280c071403f81ea00fa0c6c0af031a2e6203fcaab01ca01fa0d9c7c10f7e01820c2ca23165e06d205ac7710169049e0c28d2110ee052c5018bb501c7047407140b5818a288c0d98b9880ff035c05a807e81c706240718da907d6049a0deca23097606220dacd2114060cfc0c440e381ea038a0c4c5d10eea03145cc80b101ae06240d289208367069c05840e3818a035c07141378b3204da0d5ca23034f2aac06b41a58a4a3652066c2d90199068615280cc833b0074152409f813e0a920c9c4350915061e43b80d11a5a34bc49c8d2110562b7427d8b2e826f1a3442b8733026d06060c08a79030d0646314882714bd063e49e84c7070501e61ce862100f105ee2f7817a815b215c124858d0d0d00fe06b80ad007d0636053818b9242062201cc23d094200e200ec269003a024a04fc445013e19ea0c4cdcb080502d66e480b4815b372405640d79b92100a057cdd1015d03166e880c4815702ac06b4187865e035a0c2c4c101ad0606197876082ff2cf42f8417b9696343a0b9c3750829001e162800681e72d344ca4047808e2662006c01100190146079805082d30c2c082416797862f140da855e82bb184c30b848482b302fc4324157839e0734259414d8aea0e620a4c4bd12f902a61ad80a90569051e1aa8ad282831bdc41b413d8c861bdc4b0412f91be370426a8875017d04ae2a2868d13f9049e29289a0824b1bdc2cc88df02e5048e3af832c824334842f78b2e823f193c37b81e0819f024406741198a26169207cc1f91a0503b646f85990885039e6cf80ec81b714c421e841a81a7039429240cb91be119a064c353126502f64aa88df0e7a16641ea88a0814310ec3c940958a22032a049c2690a4502164d2895514fd0206681802880ff02c45cc407d932a0d64316406f84221232024c99d038208a200ec01d04e9011e3458b028083000c4ce8995011a08bc1e8886b039e135a01fc0a7173100e61b1844a806f265c01b88c5054d00764bd8904801334841028b2e800f0a6c3f286b28007007401c8009000626944a8899f000e01fc4ca808f007e19c43dc892f109a190c53f8349132e1b941ba87a30856214c428873d003a034c28a88df08621fd403287c512ee03e453a403f80060bc40038995011e0d641964037932e0ffc2bf82570b2d001e0018009134a2544321801d000e26844cf8a7f06ea00dc4cb8049064d00de00389a1003a000c00489a512a2267c3218a7f06ea00dc0248326806f1b9400e8003001226944a8899f0f72190c53f8853125e213401b80410afe00fa020c995046e1cf4145829d0ebe0f4c020804707a60dd439e83f5113621cc468811914e9011e3c985150bd500de3728009134a000c3218951133e29fc42980370afe00fa01bc037000614d41a28995011e007c1458009134a267c3dc892f0ebe0a6c1b2864312a229fc42683750e7a007400389a107a60e7c53a88bf0a022344395804702261754049807d132a08dc0478317073601bc28a88eb138d01f6019889b083602843c94047933e1d7c01b8995011e007c1458003001226943dc892f0c86254453f884d14ea0e7c1e986e510a60dd439e8047000600dc00489a5133e2654047801f0f7224bc1cf86e50a8e0fc2023c89b0f26143c0234049833a034a020c159057900fe07c85bf008d00de0018009134a2544321801d133e11ac3dc892f12ca258c01b86e5109a1d7c069851507ae0f6458183d2806f00244d2800312a2267c3218a7f06ea1cf400e8995046e001c4d08997064e04f42f54009858a00dc00389a1132a023c00e835106b2002441c4037800e268400e8995011e010200ec003132a023c01b899f003a2b0c00389a1133e00dc001801d132a00fc4cb836f064e023c1ac8080807f1d7c00389a1006e000c4cf801d153e1cf431a86e504ca00fc49789910b1206a409283a707aa1f1437986f901b60124318839d07a621941248a4b105a2ae201fc6e5000e268401b8003133e00741b7803f0bfe265404786351ba2340c064807d06ca0d7402480850c6206943f680e7030e0be44e3407d800e3744001899f0bfe268401f8d03019200dc00e8a9f04ca1b943af873d06de26544ac8635014601240908631107e204449a87d70de61be40914037932a023c00189590c6a001c4d080bd0e7a267c01b84dd11c2110404a87b9125e25944b18625084e1e8c39b842900fa0bb44cb811f0dca018c1ff831f109a)))) (q (q (ReplayFast.packedGroup 6 0x1a5c4b18198808f005446f85990012054404d8213040e268402386b5009e2694162899506b21d2c376885b133e154c49e87290146018c14d829d033209ec31a805f07a61ecc03f85fd0856030c2c38113012a104c124878b071613d2031c995009e2ba44d2405f8d1a050c4b987a912b62d92027c0151342011c35a88df0b3200240a8809b0426081c31d8953125a210c2b181fd0e7e26541ac82330e96048c4cf85530e5202944b989ad07a6025447485fd0b0d011e02f800912522684027801511be16640a8809b0426081c31d8953125a07f44ca83590246267c02385530e5200bc14e80a50cee1a0c0a1858b00fe17f421580c30b0e044c04a837680bf11cc4ca405b933e004c497884d07a62e9c46c85110a26125c10182450ada007a023c09b008e0cc200cc5850dca006202cc51512122652006c5ef005232d46648a97175e002c23b8755015611145c8884b030e18bc5118941067e06240068b2f1a5a34bc49c8d2110562b7459c80b6808f26844cf80091252054404d897d058210ac00740418ebe0c7a01fc941001b17bc2d7802910ee0612004c09b002a265c0048599132a0b1419d83590246003431a86f70b6e1724076857d0a2a07d44cf80a30aa621941b781430b3a010a006c997002a2654004833b0bde33245d78b9b0526186448282a5165a2e440bf81a1196a1d3c3aa82c501360d6409188df0b32180461681bd16a22ec44a08555001a11345f48bff16722aa41f4817b133e340c051855303021bf41b780dd007e267c051844d11be16644cb89590e7a02d40ac805f043a0ae402385b90b6a054c4028af906ce28fc38e87fd09e500fe68c86ef175a0cfc01f8997132a002419d899f0146026c006844d058a0d6409185990b1218ec4a9808d125e02144278049008229d429d821d09f100fe01f836f0b3214442be88d101da0d4c2e78235053a15aa01fc03f020207040198d9501ca02bc5cc80a701ae2aac2398da8807f23dc07b803f1b52016c26187ed012100366648015175e2e6c14989970c3224141528b2d172205fc6168b510c0226540de8bb100120cec2f78cb5128215540d0874f0eaa0b1404d83590246237c2cc89a302c605842be899f1a06028c2a98181165e0dbc02c8997002a2654004833b133e028c0b089a3058a026c1ac812311be256439e8b73005e135c2d4800d00c602ec0ac85050d1a038a02ccd1901a2348404684f717fe2fa459c8aa907d21bbc5d6833f01b209642d282bb00c614540e785a901be132438780590721036643288f701ee00fc6d4834f01b22c32046c99f002a16644cb857d132a237c04d863b12a6021443285a5011a0aec06385150569038e2a28280816f063c53c8a02807f174401f4063932e0ae408b88b88013265c00a89a50c76002437b85b700c6254c2cc88df01da138424482bf0a2a185c59b81f5133e16ec4ec81b3125e0bb414b868f129e01844d8853b0e9901f65f484348013269431d8015175e2e6c14989970c3224140d08cc9013630b40da8b51061604144a98599165a2e440de8bb11a8600244cb8015132a269425a88df0b3218ec04d89a302c215f41ac87dd00fa2444196819f133e093c3af8347125e0bb412281190085002607c8453196a267c68185ef128226fc4978181165e3654020814b0012026c4ca802f09b208942e580b7053a1502004cbff0012265c4cf89bf1b2a340c5d78b9b165a2e4461686190c0217fc5b88a2301c6280c37e83e915522fa459c40099a3234840048a2301c6063c5f48b3880fb0d0c145807c810b02144cf41bd975e2e6c5c88c2d0526265c30c890517d2064a0dac293120a0a945f486da82eb265c249805102e9063646f873d04061fcc2888430801f1c444cf8729125e1fa40f2853b0eba003c4bb403f807e1dd40d2818c831f1c04377841e80fb1f7438b40179a062e344cf8181165e01f400b85ff10d901a600a859911be084c0a889b3040e010434684430a2201a20bac9b50489056e00083a50185048658d830881a33464681812101a1045e11a8930822b076c35040f3814e035c29240d9934a126c3f6818f00b60b2c13d40cf9a5a34bc47b882502ea0ef2004cd0306362504681899f10ee034400488f680df005402480ed0b3a1444021405f840e01ba018c0310e6e017c00040b58a8a04ac51f8aee812318f4021408d8456071422689310a8e0ae2042c63b125e251203fc3d3077621242888ab680fb34642aa80ab002e288c0688d03166101be0e884e6809300542cc8995011a081c07687e30286144443240418d1622644d940398c6a16ea019ca6f09aa25e406f8615046a2e0a00bc14b00fd00564cf8015000601044d280170522265c46b8994802f01044d2863b133e263400ac0150136114a00ac9a11a8611ec2f78cc9196a36545f48041134a18ec3008d03133e056c0018c2d002a0dd41b480851b52346400b89a10082269400a863b133e24bc1b489530c4a1f041ba82ed06e2000c6a18be9128a00cc374824d044500ce001807d1736235c4ca4017932e2e7408b821311ae2904149801716562ffc04880cf15c2098c477884b16a205a431780290b5e250443b814b0379005600180b50072056c4d080330006026c0378d4308f636545f48041134a18ec4cf892f128a01243af8491063e2a2426e88fd084a111c5cd8b5709ca) (q (ReplayFast.packedGroup 6 0x94013403b80760f4c3c98781038e092409686050b31011e3fe88f1073900ee2c682168067264c16284810bc900864cf802100be2672010c6f700be00842b389988043027449580130ca20084020804712ed00864c988c90e521724495801306262dcc4ca40118022267c010805f133a16240ba899880232654010899f13261ca4009803b058a015401d87e50ebe00844cf89930e5200cc49580130022210c0a7811b00ae1b5c5b980a3042a14e4308831d170e27141fa810d13c212a202ac70f00aa028c12f4057829e0a543f2875f0042267c39480331256004c00888430e7a015c350899902260434041841907ea02fa02bc59b05a900ee4c9808f158500ce4cf803b132500864ca89931332023c01e805f133a190c008802112a229744cf82c506b22b0c2c48013125e216c14e873d11be016c2c788af02de0b5425489eb121a060c2898641036d00864d0836f1326017c4ce8995133229744cf80a30b120084009892f0b6e1f544cb853b085200ca010c075093e264c01e899f0146237c36b82c506b2023c10a8013125e282400b885b017e0924266858f004201645784027933a193c37b82ea802301744ce81a9132a26644c9899f125e004c0478ac30fca0a745b98345068e0b141a8802f00ea0d64251805d133a190c03787e7132e12741bd806900221e1412083f700ae02cc127825f0ce602243f4852d0e561c744d083b70faa10a4200825d07da11641d8841b0a3e0ecc4b286e102ca0a9c22b807b004d00464c98999133e004c162808f158601c43f2829d06b2048c5b98345068e0d440178075094601744ce864300de1f9c4cb837b002204a40a7870501b6268404b85390c221b5c18387f50ff61ff440a82710f3e02b2037c05d133a1bda034c0eb01d20862011c1550132008a031c5ef199232d468c8a9701560202024c04900c6208c31440638092064202fc999000a264a02ec993000a2662029c86501fe29d4124842b0486032201ec03d1325013e1638b42807f332465a8755007d012640e881f14bd011e09a8632807b0014001899c8073053403040359b26268466481f910ee288c4a08b2f1a42280c08e80d3015e03cc5cc40338a5a171a018c9970b2e121c411815c803324f400c402b8636250443b8b2f14463484501833f0ba203d4057802a805b265404782a88057035c0538b98803f2504068401b846a04c200bc8bb133d005647b86f10c0d00260a1807e800b00140048a5d134900260048005133e0a5431d89530dbe0bbc4978a5d0d2d00260028295132a005c4cb8009038226843458005133e166414a809b0c76254c4978899002a16dc4d189b2802b0054278816302c2051a00ac9970012254c31d8995000a005432985a5046a14541b080a9018d005e57489a480132654002829500122ba44d24009932a001414a8ae9132e00144cf892f052a0bbc4a9863b06aa00542cc809b12da268400484f10ce200d400b86f70b5a023414b894f0b76050c30584e10d1e2534243881d066d005e00a8005052a267c177863b12a625b44d0800909e216644cb809b06aa24bc34b8713010a00cc2978baf17360a4c3f882a50c322cb45c8817f0c0201f413e8cb5037a0bd4616803517fe06841858301095a36a46ca8be916722aa46a18581002d002600282950136058c0b08146800b00240a880050d16006c00f899506b200240a8801b0852173c002868b0b32026c10982070c76254c4b0819b167607d433b899f011a14a200fc9a509ee16c40ab819916d600e200dc995000a1a2c0048151134207044538583072a269437682c5133e1ed449e872906ea19e40188737053a066418886351249001600481510136084c1038047085226543a5802d0e9626540048151008e10a42e785990136084c103863b12a6013c1ac805f0ebe0a7433b898708be050c2c580770f660014162836f003e106c4cf801300920004395801b005601741cb826a805b26942d8836f02ae0664376875f083618d44cf82c508de2dac051806f02b616ec000802d0b162602006c99f0c6a237c2cc89590e7a0f0c1af803d025602fc344868f08fa233c5898833106a1ffc4558aff0b3e0e7a002c015132a18ec04d80090426054402384290b9e017c14e86770ebe1d2c4a982070b32050c4c38691009e0d6446f8063133e0034002892f0012054400a809b0426081c31d89870d12254c2cc814311be110c14b84b5009216dc289898f105a11444a78516800b023427087db0c16276409b85150372001406f82470a3204440298144801b026c00a8599008e1d2c31d804f00be1d7c00481510426081c21485cf132a0a7433b89870b16254c0a187b306b2018c4cf800d12a607f43948843003e1e0c42f84e2801b36546818d43125e36a42f78cc9196a2ebc3008bff00162cb404f84450da61d3c3aa8d19185a2d445f48a97005200340558b9d029601a2046c6cf0b86171431540638c76117c03b89870b16254c21488df0b320da420d83cf079a0f1417d899f059207f415e892f06da1a5c395888910f202fc27689d880bf26544a9863b0012011c2148151013616c40b9899f05822872027c9530c7626540048151008e10a42e788df0b32026c10982070e7a0fe420a8491053a02fc33b88cf130e117c0a183df007a2abc3448731017a0f5441988350ffe22ac16e850b13be) (ReplayFast.packedGroup 6 0xf3c322881b1b25021e12480bf0ebe010409187e90c8a052203cc6a30a7603cc0bf8b51005201e433e8021804224dc4bb854c80f3000c002899d133e2db400f89930d4614ec01983691a5e023c46f8d431a0634641ac8127008a365405f82b6808b267c040875d126e0112024c005133a009c01288df0caa19f41ce80791116144407b400f9342003c4d2403f800a2674034899f16da000c00f82e5010219544268a090a7e1a8c1ac808902d619ac41d82c707960f3c403875f0e1e199c2a682510d6e035201cc005133a267c1728027004a2db432a879d07a60f6429f86a30cba1b84333401d807a2ebc00e4013933e2f0c5e2877d0092188c351853f14be0f4c0098b10804700144ce899f16da1954615802301f6040c29f86a70d4618bc0b58be9068210d45ce81f2804700e44c988cb007e00144ce8993119604e459680230ded00fe4cf853b000a26741728027004a1954615803d175e132c59686cb0d7e2c6c1848b9d01a616643438801057e1a3c3a684868073267c5b68005133a00e401081fe8073267c040803d000a26740304033933e0204002899d1342036424983d312ee15341224023800a30ac01e8baf016a2e74090401f9122222422d4003933e2db4002899d0caa350c615803d175e36a4040800300720b9401280270046151c2db83bf0faa1b2c5ce853b09960a4c351813f009224140d08b4716a205a40438033134236542148491025e00fc68180290ffa007a043c005133a267c01c8b6d03fd00fe4c9803d175e2e74002899d133e0b94012802716da14ec3518049119630ac5968b1b0611008e002899d133e00e45b681ff004600cc4d084290042000c4c9808f0ebe12444bb824f123a1f1a011c021133e020446f8b6d00461cf405f803d11be00144ce86f70b32018445182bf032a080a011c03d175e2cb422281a1013e00cc6ca89a1004200144ce899f0072000c4c9808f0102237c6d48d431a0630ac2f78cc91a32179c1ac802f011232d423b8755004600144ce899f05ca009c01288df16da2824043853b0d4620a44108825007d021e002803d0042267c040899d00c1008e69685af02961bdc03087db09c2093c28a87c7017a008c57980e1048216ac0858771014e035c5558a2310ee00a45a8806b03b20452022c99f0ebe1d7409185a30c8a1244214808d1342195c3fc403f800a267401e86f7139d00e64cf8005133a00f401c802101a100e64cf8081007a00144ce80550faa237c0638599000a267c01e899d00aa02043ea88df0072180c37b4039933e00144ce8993011e011c2f4832500aa0b2404085150a2602f448f8245016609443c281d48007267c002899d06ea2db400182c903fd000e4cf8005133a0d644c980810bca0a7401f80d90cc2093c01c8003132500fe4cf8005133a19541ba867d06b2264c2f2840d011e0ccc1a28351007a022404088df16da350c061873f06060bec4ad8087015201543ea80c7008a059c01f80fb01d500fe01e8005133a267c07883751326195433e8359011e0ccc38881230bce32d468c8da916da340c61585ef11ee2fa405880cd08ee1b6c5a8803f0326010c5ce81f281870dd406140f7800a267401e86050d7a1822075c005133a00f437b80ea81e700f45d7899316360bca078cbaf003901c646f899f16da00144ce8729092625cc0388513082503be5cd82da81d71664593407b80ea0d6403d406386f636a4077401f999232d4031801f02961dc407540ef834e029a075c1ab014d031607a80d7014d016602c8992815f0634032402d805a264a003c0ad000e264a053c0a7015e0312074c39d0a420bf2071c433132503761d6899280470a7401140b5800a02d206dc0050e06269206cc3951349035629b8244814f029c5cc4005800a264a066cbe9133200f45d780cc81632fa44cc803d175e0b62053c0b10022029a069c953134900e601c89a4806b004401a402b802200aa068c1b3134902be00880ae819705344d240c9827a2692063c11f1349030e06589a48183004408740bd81aa269205bc01109a502d62b389a4815b00444dd40ab802211b2054c45d1349027600888f881370a444d24099802212e204bc0110f59024606089a4811b10644d24089937a2692042c2271349020e14b89a481030bb44d2407d8f6e2692038c98f134901be008838e809b004402640698b5a269202ec4b51349016e008846880af004423840558f822692023c2c1134900ee3df89a48067210c4d2402792c62692012c9651349008642989a4802f36540934011802200f44cc4013933e1c8c28581ef105a13ca008c01100be2672008c0171332017c37b80110e0616244cf8013125e08e401287d48023266402f86f70022159c0d44011933e005c487890d11ea26642c480110c9e254c37b805f004200943ea82450b2615c4341865907e606a2012c9a1132e10a44c9836f049e14ec4ca83590146152c296841a804303c40778060802f005c14589930672265200bc8df00661d7c010805f133a264c4cf8a5d0e5224ac00980110dee193c4a98995011e2dcc1ac80a30a7218cc308803b133e004c30882c51256267437b864f12a6144c2888047002e144428982c50dee09642c688f102662c6403b849b00b1005e1e982490f0223540e380170b4e0b5c2ad847d0cd6142403b82af082e153c2c985f712ca))) (q (ReplayFast.packedGroup 6 0x36a4432801d173a087a000c2c500b6015c3f68000801f0dbc0104009801e00144ce8003003618d401e86f71326023c561829d0ebe179c4cf80a30022256c41b88df04f203b42cc85bb0c0a050c004858b082610ac3c9812d0e721e043ea872b049e01cc29985c68023003c002899d0006006c31a803d0dee264c0478ac30ebe0d64162899f0146237c13c85990b861814008803d0b3200144ce86350dee267c4798543028601842ce873906ea012a008c01101fa042441b84af02da186c4a4895700ee0ef417d86e70e7e0282008c03d11be00144ce86f70b32181413c854701da264c0478ac30ebe0d642f382c5133e028c1e9807f08261e4c21586270e7e05f4027804d1221003e6818d190bde33240028c2b1326000c2f38cb50036180401e8baf17fe002c23b87550b5e26746a1800f0b9203f4080877d173a0a4c5f480b1120a212c035827d0c5e00a44a08877165e288c69083e314060b6c59c8aa907d21bbc19a80e709aa0312007cd031a3217bc66480051856264c00185e7196a006c300803d175e2ffc00584770eaa16bc0478ac306b20b144cf80a31a86003c5148b2d088a027c2f18b51005221dc51183e30b32004401187ed127a02dc4d0801f002d008e01e8003003616640028c2b175e2cb404f84450bc62d442888d031a3217bc66489930bce32d43008bff001611dc3aa85af133a18d437b808f15860a740178d4300da00044ad849b028636a426a802a802316641628099003e008c0088b668047008402d400f8ebe003c01188e5000a267431a859912ae16ec20b858b02762b6a011c75f058a267c002899d007a264c37b8635001e151c2db88df004606bc13081bf035a00144ce86350dee0b144cf81a3017e1e4c42b82490f3614fc013899f0a7e00144ce86350dee0b141bd849b10ce199c2b286e702be1db2013c12504121ea44ad84370416159400b89a080471f54127813b122207a402685990f52150c302858b082623a4313817c804326846c9852501ca018a00fc005133a18d437b895b03d2050c384813b0566025a000cd431a32340c2f78cc91326000c2f38cb5007a2cb4222808f15860a74017806d12822cbc6908a0300361d7c002899d0c6a267c28880a300862fa46158601175e2ffc00584770eaa16bc04f85e316a200a443b8a2307c600d400e836f1b5210a401e8b2d175e2e745c88d431a0634642f78cc9000a30ac4c980030bce32d400d860117fe002c23b87550b5e027c22285e316a200a443b8a2307c60d64047851501be0b144cf83eb01ea029c06b811d01ce365419a806f0dde00041f4841b1552152c59c82cd04da06c200ec941165e348450183e30ba200ac3ba81a50316029a00dc993011e2b0c14e802f06b20b144cf80a316e6030424f80ad0fca001c357809d13421c3c05583b900ce0fdc05d80b906ea1044205872904160a640bc401786de219a007c005133a00f437b87da8007237c4c9899f001e2854164819f13ae015401e8005133a00ec3ea8003002e096400d84a700ea00b402c8196802f000c4cf800f059200ec02a89930d32067c1ac89d702461c4465a803d000a26743ea8d4318562ebc00f8003133e003c50a82c913261a640cf835913ae048c3888345196a00144ce8b6d0caa350c61584a3094e252c5b0807b0e7e2fa405880cd037602fc23b801d0db62d4400b8193007a2ebc0218b9d05b5007e5ff86010dee002c23b8093033a007c01e8bff01262fa4425401f8bc609f431784e1133e28541ac82c9000a267400b866b0111005e68180290bde33243aa899f11ee32d450a8d1912822cbc0388016801f264c2f3800e803700144ce865501a60502009c03d175e00146158b2d0611003e0018005133a264c047800f019603642148369002601143af89770922093c48e87c68027000c06c8369085200144ce80c901960964084810101fa267c5b6801f1326023c172808111be0d640178089094e00fc009803d0a8e191402c80e300361e4a009c97d08360a741e782fd1526042c00985150a2602f412280e10a7609543514013807a163c084810111be00144ce899301ee187c4a6817c801f000c4c9808f06b2004c3af8041024619144be83c9001d004e002899d133e2db4001801f007200cc0108d191a0617bc6648cb505ca00940138013003a008c4a08b2f185600f45d781a108ee1d5415288df0caa350c4c980bf11ee2c6c179817f16a200a40938d9513190116002899d0caa267c33e88790b1e2db400f82e5004e0094022899f000a267401e853b00ca204c40b84c502ed0116002899d0caa267c33e83c7010200f446f87d5126e2754289854d0bbe05c43cd82a7010900fe09186450921003e214800e8043267c5b68005133a195433e80af004100ce0018039000a26744cf8b6d003e340c2f78cc9196a0b940128027002600740118941165e30ac01e8baf034211dc3aa82a50caa00fc03c8003007200fc002899d133e2db400f8993011e0b9401288df009201a41ac853b0fc21f7c0198369008a02fc3d9854d02b21e040f8854f12020b5a034c003007200fc01e8005133a01a468185ef199232d44cf8b6d05ca0094013801f002600740118941165e30ac5d781a108ee1d541528993011e237c68c83590112129c5f486db16a200a40438d431a06267c07f81e311ee03a405281270796) (q (ReplayFast.packedGroup 5 0x26644cf800b0012003a001c993132a023c4cc8007000626844cf80050021000e4ca899f0006264c45686451015000e0018996800b0a544cd800c800700140014011800a034a007c00503fd0036002896c801700145b64009800a011a003c655000b264c4cc8a5d0001000e4c989990caa2db437285c105060ff414a808f06b60b242d187af052a0c645b6865501a61bdc31280ed0f12014a000c995133e0014615803d175e264c4658001132e2e6c30c8003000e285404d8b1b165a0c2400540078002265c003800300b9001e01e8005133a00042e0899f000e14fc1e98b1b0a762ebc4cb8b9b185618644c988cb12ee00240288513165a0c2400588d911bd00264cf80070a76000c1228080800f267c0018b6d000200144ce8007001a264c46580010006001c4cf8005133a2db43518997001200f45cd861901061b942db8a4b1636004c0058091006e205437a8450801b078c37b8003133e00144ce8001132e00f45d78b9b185618645b685b71326232c5968b1b0612002c42684508017340c0028c2b007a00044cb8b9b05261fc430c8baf054a267400180ef02fe2d440fc8cc91a86264c00481a102d2267c04185c10bde34642f38cb512822cbc37b8d95133a16dc46f8015024d0026002899d004a1bec06d4007933e2db43518005132e267404186e50b6e161403e882d0062083c4d240038b32264c0478005133a00f400089970b6e17044cf80a315860b142f380030ebe006c37b8635057e18544328019028626841b7859d0085000e00280011326023c561899f014626742e080068003264c001808f133e00144ce803d01462b0c2f3875f000234b4697882b0dee002447b89c107a6144447488df0b3209e41c08793012a151c2e1873902fa018408387d2801300144c98003133e00042ff801b133a18d437b8559011e0b1412c88370d1616344ad868500ee016407e84db000a267401e895713d6131437380ce8003000c4c9808f15860a743af802f133e028c002899d0002237c39e80bf000e04044dc858f01160272003c75f11be1cf405f899f073a0024060800713420fdc1054009800a267437b800c8003350c6818d190bde33240028c2b1326000c2f38cb50036180401e8baf17fe002c23b87550b5e0024596809f088a178c5a8802910ee288c1f18515133a18d437b8359058a023c2cc800f0002096441b84af12b601dc06e40018006267c05189930bce2dcc19e8345011e2b0c3af8d19003600242888b2d0002350c6818005185600f45d7809f088a178c5a8802910ee288c2f78cc9196a18045ff800b08ee1d542d7899d0c6a1bdc4cf895b0932123c24d814302ce) (ReplayFast.packedGroup 0 0x9990002017c4ce899300060dd414a8995011e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800400a000008080005000000004000800089000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800400a000008080005000000004000800089000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800400a000008080005000000004000800089000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 84, 87, 91, 107, 122, 156, 158, 175, 183, 205, 207, 218, 231, 234] 0x4800400a000008080005000000004000800089000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
