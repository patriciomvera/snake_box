import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e3346584b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646a899)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c53867)) (.fork (leaf 0x14227c4b88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xbc5712e0)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1de3446784f)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2b45582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1d639c71863)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3646b857)) (.fork (leaf 0x19e27c4780f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b454831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14227c4e821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ba3544a855)) (.fork (leaf 0x19a2744888d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1e23a473869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c66851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239c718a7)) (.fork (leaf 0x17a2844e88d) (leaf 0x138840))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12e25449883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15629451883) (leaf 0x140850))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x123816)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c43786d) (leaf 0x12681c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62855)) (.fork (leaf 0x1962ac45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6d05a)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1be27c4d897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc05792f0)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021e43b869) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744d88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1d239c728e3)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c69857)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x15a29416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844e899) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xcf597242)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d439865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822e45a8a9) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x19222424809)) (.fork (leaf 0x1822c4578a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xc758730c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2944682d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11b806)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c64859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x124818)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6588b)) (.fork (leaf 0x10716f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc738cf)) (.fork (leaf 0x10e1a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba35469895)) (.fork (leaf 0x13623c45883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5602c)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1be2844f88f) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11d80a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x17627c4d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c69857)) (.fork (leaf 0x11018f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xcd593242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1722a453889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1101df)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44680d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4781f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x104169) (leaf 0x11f88e)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467891)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17a2b45588d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb5563234)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a625c49883) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xea1942a845)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1662ac51883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xd55a3246)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3446684d)) (.fork (leaf 0xee1d439833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15a2744688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x610a212422843084)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11e88c)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2744d88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb155b2b4)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x14227448821) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd159b244)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be3646b897)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1341680d)) (.fork (leaf 0x1822c457831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3b4758ab)) (.fork (leaf 0x14227c4e899) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x120890)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0x15224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xb956b236)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a899)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x20238440861)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d63346588b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235469855)) (.fork (leaf 0x13623445883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x4e01c)) (.fork (leaf 0x1622bc5582f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14227c4b81f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1dc39857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbe15c0f817)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x121812)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778b1)) (.fork (leaf 0x15229c52889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x117197) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12620c09803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xc4d82302)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x110a1f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb4561234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1a625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c629451883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xd45a1246)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c437831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x13a2444688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x79072)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1de3ac738e3)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c63897)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2cc51833) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1822844e891) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x122894)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc32855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c69857)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc54831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc8589310)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e234466891)) (.fork (leaf 0x18628c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c71867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb8569236)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da374668cb)) (.fork (leaf 0x10a16f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1111a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2dc53897) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea354698c5)) (.fork (leaf 0x15626c45883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x5a034)) (.fork (leaf 0x15e2ac5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be2844f81f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbf57723a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea39462865)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1da3ac668cb)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xce595242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d439865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1622a452889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10f18d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc56891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x14622c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb6565234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a626c49883) (leaf 0x132834))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23344684d)) (.fork (leaf 0xee1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235462895)) (.fork (leaf 0x19a2b44688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021f43a86d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17a2744d81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xb255d2b8)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1a22c448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1c22844e821) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10716d) (leaf 0xd259d338)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be3446784f)) (.fork (leaf 0x1ea1d432855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc48831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1822844f89d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xca58d240)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10f1d3)) (.fork (leaf 0x15226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xba56d236)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a25449815) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd9dac248)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6334658c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2b452825) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc53897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x11e23445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x87)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1be2844f897) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2ec5583b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c4b857)) (.fork (leaf 0x19e2bc4780f) (leaf 0x130830))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b448831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc53827) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x110197) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11620c05803)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xc4581300)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45582d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744681d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11a804)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13625449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2e45a895) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16629451883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x123896)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c437869) (leaf 0x12689c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea35469855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x72064)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x128649276))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43a869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x112a23)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1da3ac728e3)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c17827)) (.fork (leaf 0x1762d459893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1422744c821) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x122814)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d439855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822e45a899) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xc7d8830e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c234466891)) (.fork (leaf 0x18624c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1da2b45282d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb7d68236)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646b899)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x124898)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c6584b)) (.fork (leaf 0x108a0f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x10f1a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10815d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba35469855)) (.fork (leaf 0x15623c45883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5702e)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11d88a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5589b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee35c698c7)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1422741081d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x12222408809)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc658523e)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0x12622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17a2b45582d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c638a7)) (.fork (leaf 0x17a2744681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb5d64234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b235c6a859)) (.fork (leaf 0x16626c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2d452895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3446688d)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19a2744688b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c72869)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xc2d7e23c)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0x104a07) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea19422825) (leaf 0xb1d5c2b6)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1a228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844e821) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10216d) (leaf 0xd1d9c244)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d432855) (leaf 0x128820))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d639471863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be3646b857)) (.fork (leaf 0x19e27c4788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3b47586b)) (.fork (leaf 0x14227c4e891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xc9d8c240)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x19224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb9d6c236)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d633c658c3)) (.fork (leaf 0x10116f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758cf)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2dc59837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15623445883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x4f01e)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xbdd742e6)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1cc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b45588b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a472865)) (.fork (leaf 0x17627c4d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1de39c678c7)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be35c69897)) (.fork (leaf 0x10d18f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13e25c0f817)) (.fork (leaf 0x10e1b1) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x121892)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1622a453889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2744680d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x14620c11803)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4781f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11f80e)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c64851)) (.fork (leaf 0x1021fc3783f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1141fb)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb4d62234)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13625c49883) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x20230440841)) (.fork (leaf 0x1722d452895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15629c51883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xd4da2246)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11e80c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e434859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb0d5a2b2)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1c22844e891) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xd0d9a244)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ea1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e2bc4888f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c457891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x120810)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae354698c3)) (.fork (leaf 0x13224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xb8d6a236)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee35c3b857)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [43, 59, 107, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da344668c5)) (.fork (leaf 0x10c16f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1131a5) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x19626c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x6a054)) (.fork (leaf 0x17e2bc5588f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10f19b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1b235c6a8d3)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae34c63857)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xda19416825)) (.fork (leaf 0x16e2d459833) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1822844e899) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xced96242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d439855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722a452889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722dc54839) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13e2444788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15222414809)) (.fork (leaf 0x1622bc56831) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc758723e)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x18622c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2b45288d) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x139842))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xb6d66234)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x1a62cc49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x15a2744888d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021f43a85d) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1121ab) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1422744a81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04262))) (.fork (.fork (leaf 0x102159) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d632c5586b)) (.fork (leaf 0x14e29451883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd2d9e33a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c63857)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c457831) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1c22844f89d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xcad8e240)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1181d3)) (.fork (leaf 0x19226444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x85)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee39c63867)) (.fork (leaf 0x1be2844f89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xbbd702de)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235464859)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2a452825) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12581a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdde1bb8a84872f03b40f54393834e070a0bbc17715150e463bb8a8c820b041409e81f287131a74597869e87030b8c548437990b6217455043778ae22c842b74375951219dc597867486e72a4448a82e4833f067c0f94371909a2d2c4254325864a2a3a1b6ca890ede192454484a513f219da039c0730a122a3a1b5c1af034e06b40d881e7149a1c4c000861f03d50da6545861d0d390d9e0fc85f30c8a17b21b2c1f90362187c2f6436385860afc0f743518e620cea1a7c7730ef22a8219ec84f168e214a19dc85f10b207ca198c80b141e212a197c4a310be20b2196c33508550ca62ba8a8486472394191432795220bfc1724325832a22b4191c8e903e50c862bc8a84863f113420f431d8f96265c4a9431b90ee21e40f54195951e22a40ca88ac862f2a44125828486233cec7a5427584ea35ea185c2751af10c2613a8d7685d709d46ba42e784ea35ca110c22119110b6e1108c8685b3088464242d78442320a169c221190108ee11d8c7a85a308ec63c42cd847631da165c23b18e90b2611d8c72847b08f462e42c7847a316a15dc23d18b10ac611e8c56855b08f462a42ab80163132133c26717f50a9e1338bf88547099c5fb429b84ce2fd211cc23917b508fe11f8bca851b08fc5e4424184822ef2117c2411775088e5d68223045e2e7a144c223173508d65408234820329f408040539502014a143c7e113090a1617b82e485031f244cb895480ab01540f342779b1e1f8c6c842759ade00046b8427186060ba20b6c16d151509ae507898e84d32f4c5ea82438a0e2a3211ecc5103f2314a11dcc6f0c4631c2119cc5f15a23182114cc8b191a04b6096813915121904545422198fa081463f420f987a30ec6088acb1825002e0058c37184d002e134826b04ce2ff41228bef04862f7c11f8bd1047a088411482330476083c0058f491e8e2d82005c00b16dd083e1078b7c847708ec5c3423384662e52114c229174908861108bb4847b08f45e1426b97fe303a134c267048a08e46118c251822304c5ff8c0b17f62fb45ed8bd315822f52111c223171207d45c5422384462e32133cbf104062fca122c23904862f7211cc24504ce08e41178223175e2ec45d48b9d173e2e645c680b71715099e1208bbe848b08fc5e642438486090411e8bc0848708fc5e74241976e000c5dc423f978a07dc5e3423d844208e45d94221845208845d14229846608a45c94233847608cc5c2423b847608f47a38f4516bd08f60058b6c8477083c5bd4239844208bc5d04221845208845c84229846608a45c14233846608e47a28f4316b908e60058b6a8467083c5bc422f8442088c5c74221845208845c04229845208bc7a18f4116b508be0058b688453083c5bb422384422dfc11182291e7e3cf45ab422980162d92111c20f16e5088611082231e823cfc5ac422380162d9a110cb75041f2a045b8400b94fa2d8a004c009160e002a106c009160a002a105c0091606002a104c0091602002a103c00915f2002a003c00915ce002a002c0051562001a102c005155e001a101c005155a001a001c0051556001a000c0011552000a0fcc001154e000a0fbc001154a000a0fac0011546000a0f9ca8314fe2a720f7ca8114fa2a6a0f5ca7f15062a620f3ca7d15022a5a0f2ca770015078653a800a837f29cc00541bd94da002a0ddca5500150686495800a833f1fdc003419d8fea001a0ccc7f3000d065e3f88006832b1fbc00341918fda001a0c7c7eb000d061e3f4800682f31f9c00341758f72000a0b8c7b7000505ae3da800282cb1ecc00141638f62000a0b0c7a90015057e31b800682b718d4003414f8c66001a09fc631000d04f63178006827718b400341338c56001a08dc629000d04663138006822f189400341158bd2000a089c5e7000504462f08002821b14e400341098a6e001a082c535000d040e298800681ff14bc00340f78a5a001a07ac52b000d03ce294800681e3149c00340ef89de000a076c4ed0005039e275800281cb13a400140df89ce000a06ec4e50005036e271800281b3138400140d789ba001a06ac4db000d034e26c800681a3135c00340cf89aa001a066c4d3000d032e26880068193133c00340c7899a001a062c4cb000d030e24880028183123c00140bf891a000a05ec48b000502ee24380028173121400140b78906000a05ac00709020012059c00708fe0012057c00708fa001204fc00708f6001204dc00708f2001204bc00708ee001204ac00308ea0002049c00308e60002048c00308e20002047c00308de0002046c00308da0002045c00308d60002044c4670011021e2328008810b118c004408188aa002203fc453001101f620a800880f710440044077865a002203ac243000901b611e800480cf083c0004065841a0002031c20b00010186103800880bf0814004405d8406002202dc1170009016607b800080ab03d4000405181de0002027c0ed0001012e0498004809302440024047811a0012022c08b0009010e04480048083018c002403f80be0012015c05d000900a60158000804f00a40004025804e0002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x15cc58b8320872b071456c81c8823b2a3437c8b190ded042e1028395021605ec07e811c8b9710a454a45c98d422a2a2e2c41f152916de2148a948b6b1bd454645b38de62a322d8c6f91519001e00387ac8b5f1a9454545ad8cfe2a22148c291151d118600087ba841b083423040ad815a2a12176c2ed152116ae1748a908ae315c4542456f8ade2a1229dc5731509080e101853a8b5322bc5474211800208422d3c8ad151d137e00184de8b4b07e407c429385262a3a14ac295151d0a6614c8a8e852f0a5c54745a3840a18e22d0c1f700d102c60588a84815302a454240ab81562a12016c1f5005905ce0b98a8a882f081408e42098412105a0b7c16f151505360a68a88828f051c544414382862a220a4c1491511052e0a58a888b3b07e42f6459b8cea2a222cbc67d1511164e33b8a888b1b08345384009801229ea2c5c6f1151910862108a948b0f16c454344f183ee13c22c2c5b5150d12a62d58a8688d716b454344698b5e2a1a15dc00908d10a8e501848712a100ee01d84a91511090615d82a3188a311c1078c27185a305c5ff824085470a8c235858505462ffc1208c1918020a6c2758269051a08bc28f8289172e2adc5cc45858546304c60b8bff048111ae6088c1717fe090212bce3108d638ca0a2c14515110946128825703cd15e654287690a0a0ca22bbccc30d5e33122bac8f912022a822b6ca110ad727a45a689e08a3f147c5d544ef89de3c3a2b2c4ef1e190a8e1518c3284d309a45eb44eb89d62f922aeca8f0f9a243c454455b951a140c2a945578d3e2a2a2a9ca8d0e4a1bd22a8ceeb14263bb213ccde104f2378a2a7cd170e5234622a6ca8d0e4617e437c454b9c6223ac71945398d7a066c0f9800503dd14de6aa85271aa514d66928d1715ca3462299cde110c2378a298c41301061c4a171c2e3152113062608a8689c70cec27181f289fb13ec27e84f7151e2a1417d80a88a5f0ba457782e28a5b2a44178830f05d914ae1fa8123078114a6322864b03d5149e3cf8a868a4b074c0e2452383a60714290c1af035a079a249ca8b0c4211ba160c0cd01aa209a15ec6590cb607aa155c1f50925091632a864f03d508f63fe89f1106108ee54686f9164e1bd211cc05900ce079a119c6190e461c5a110c2c1057a2a7a005c2330a42088411d823f18da08f40058bff0472301c155820f1835002e155820f048a307c61a800b189d14861148c96846732ac6548521193208cc64d4521847e31a416882db058f08a464a423f858e14841518c35047e0914610452198960a8c6188c26854708fc60e8bff0483088c601423f844608e4604422385461484291823f0482147c111452384d22f62290c4eb17cd147e5438ba709822ea2287cd61000e358a286cd9d000a367a284cdab100236b2283ca871cd6249473644f59dc227ec77144ef9e16121c78442a79e56083479642679e66002479a42458472303413384eb048a2faa11cc2a709de09a411c44ef89d62fa2134cbd3151a2f541348073150913b630086f089d72f842098be289d330ec61e85d90ba607ca273cddb1bde37c46f08de31baa2bcc6e644e583e6080c0f744e38f8e20c2270c4870851137639287230675136e0008249042e084226cc6f71519135e30086f6873b3b041ce8ec289ab27cc4f344d38a7e126424944d18a7a14fc0f544cf8ffa13364f889e686d32a2c50a8369099a1f7426544cd88fe212a265c36903d50e6676083991d85045e546811b022e1bca264ca8d01ae07cc09d814f0de5131e54586a10956035c0f944c592aa2d0c4ab44c3950e03dc08485ac8963125c3998378895f229c54744ad8dde2a32255ca8b08de046435044978e6a1ce419d449595161e5c30d846e892338c4719843912062a3a247c9e3166a27aa212c425152901b6157806d0569123649b893903d5122e33c8a8889132a2c08b813b0d3d121e51e8a8c890b2a1c2d780f3090716ec0f944818aee2a1223fc807101207aa23ec34d0696079a1e7c3c7079e2a7a23dc925150d03ce54385af01e616aa23cc8a9151d10ae21a8339085511de2ea85d7154111d64cc89951326265c0f985cf0ba22a82239cec113363b0a238c8ff120a07ca237c69d151511b608f81c688d723d447881f288cf26744d18aa088cb24fc49e81ea88c7200c414445f867620aa22eccc919bd116e54285830b2215da22bc5110e31115658885b488a722c454744518fc228641b843f7866a0fda1d0c3a1153d113e4c48b471319112e1bc882a889317d42f644439dea082477b43f183e61f5c1f88370887f2b840e2419f81ee067a21ec1e9072510e671882c51c6510de7608ec3135226ac0f9443383e6109e3e388b088470b8c54844158c7e279a209c51f150d10467028e18840f39e41038e7a88033c54200440d85c62a42203c343083d0f2619c842087470f241d1898a874b0e9478f4401874a3c721ffc99513262a821fbc43508510fc61898a9087db2a2c1bf837b02e506c60d883eb15190fa6544876f07d10fae391871c87d319241f2ca890cf204ec33b43c987922a221d1c3a315110f7e49284bf07350f6e29e84f08793056c09f8674878b17ec0f943b3922a0ec61728a90875307cc19d87fb0f7a20b21d3c8291696209a1d2cf1904163c6a1cdc39b150d0e8e08b81190ce90e7e4068815109d0e6e2d58b210b59)) (q (ReplayFast.packedGroup 6 0x138435c83248df32a4417d85aa8def254409f89588393070c56b81c88deb1854379c7230e351bc60af81330e351bbe54485f90e460472376c9f10dd71f34219c82901a220c2192ca8f064a0c8c28184328dd312842dd84808dcf0c8c0f987c70b511b964f889310d5d1b8e54385b90a26161a370ca8f0f9a28ec23c46df894a280c41443e187c20f0236eca85121a129436aca850a0a1ddc2b846c78c7e195c2928a888d8b2a7c35fc1d103c6071a35dc7cd0c020a8a35cc6150361040e2c5810309b11ade54285b909fe0ca2357c6730d0915765478a3b0ab91a9e1aa835d0b6d1a960d581a90bd51a8e38d87190c2a144419d46a18c321c6a34fc1a70be91a765448147159e053234dca8b1432124a34ac49b0555131e425884f02f2131a321c6470c8607aa349c49d055507e632181f88d1f2a1428085b906511a2e50d83f50d110fae30c83ea8d1307cc19d87d710a91a164ac89570f921a0e2fe81f2832f255c0cb89508cff137419d867d8bfa16ca33dc933126a07aa33cca8f0a0616d408685a68cef144439286758e3a2cb438c4673932e26640f9424384862a12338c215042119b60178121005919a6115821087ef0fdc54a405180a2013c2e24667952a11342e281ab0352079a32fc349068e079a0a1c14315aa051232ec17b02fe07ba2fac1e903a6047c0e64037951200dc0bf81488bdb151c2784307860e243c54745eb84b2096c0f345e98fb611820bac17502d626122f3ce3f1c8210e42f2ce251c0e38422f1ca8501622afc05545e19d3a3ada175ce8d1cc20baa2efce371c950b9e1738e268bbb383471345db9c1a38822eccde71bf914e613b8dd08a6f36f46e8450f9b7a375a284c50f0a11147e68e8d308a1b347469b450785a6341a27accf31a0d13be6798d0c855b0ab466f4229845232e2272cc9f197111661148cb28817327c6594409881610242fa8e8e8817141c74f440988120bac2f68e62881310242f58e4c88130f742f48e3887bb0b9c2f38e2285cf0b9c2f28e0e85cf0b2c2f18dfe85970a3429b8de8851b09dc2868dd284ef09dc14682cb05ce361213bc2771b7d0a361ee828d0bc235221eec3dd0bbe34ca1eec32b0bba347a195c2d30bb63422169c2d30bb233d2169c2ad0a3e3382164c0010fba215440787ba855b09f41698cca84fb08a41648cb484530ab41148ca080d307dc03781a500d109ee13e886710da09ec27242018d6a064c29c41ff840207fa02bc32b00ad0c46205840885bf102c1ee42d188b20b7a075c45901d5088e11182d084d3088c616826909ea310a156c223055a0c446174443888613ba302c60509dd194675f8ed08c9b3af476846459d7e3b3a320cebd1d9d18ee74a8eaa8c733a5475446379cae0c2a31ace2f1c8918ce7168e448c6338bc721462f9c5a390a316ce051c3518ae6ee8df28c53377c6f946279bbe37d2312c2d91b9109d669e82748c1f34fc13a460d9a2a34a2305cd131a51182668a8d2a8017002c66b42db80163352168cc2d0559088e168822318090b466008c1884cf3c8413342c79e423c9a11fc23f19790a2611f8cba801708fc0058cc084830a24651423f8c120b1c16d82d1048208fc63546098512329a303c2891949099e7928266874b3c5c1d244ef9e0a13ba2b2cf010ac9110e76f84428c0b3b7422144eb9db613aa2fdced909d5141e2fa8e8a861739a418543099cce0c22103ce65040e141c7394207840e3a022fac5ed0bea397c2838e6e8beb081c73e45ed9c9217ae71a85e99c3e179e70585e59bf6178e6f285379b9e143613b8dba85b3363416c42d79b160b5a166cd87059914266c182ca84ef0b9c284850d1b0209dc6c9450d8a1a3682284c5091b5d09d66a882748563353c158429b9a960a6a287cd4705190b9e2f082e70a1e351429b8d568a1f143c6b245e19a5e177e68d85dd9a0a176e67885d999ba147e66382d399620b261148c9c855b3104134422989ea08a416982c918c630fc15642298452323a27acc2b0623300460a422f973208ba153cb97045d099e1888267054e3cc2133c2671e710c4618884f5054e3cba27ac2671e6d110e2218ef309ea3ba2221c4431df913ae2758ef109ea3b9a275c4431df50c2e18585071ced0c2e1038e8486130c242838e748613081c74142eb85d6141c73842eb840e39fa16cc2d905d609dc6cd42eb8a1a36a216cc5091b6d0b5e16b82d904ee366216cc50d1b4d0b5e2848db4859b0b3416b82771b2d0b5e2868da4859b14246d942cb85960b3413b8d94859b14346d142cb8a1236c213ac275059614dc6af42cb8a1e35b2158c30b056214dc6ae42b18a1e35aa14dc309053614dc6ad429b8a1e35a2146c2eb051a14dc6ac428d8a1e359a144c28905b2090463382cc851308a4649426984d20b5c16582b118c909a61148c90845f0a6c2758269051a08bc144851e8baf181454645d5924a2a1a269c52908fe07ac25d84d2883f2a54223841e8ba304ac29245cf8dfe1bf44c2447b95220bdc174447785d211ea214ca95086a10a2224c1f509a507e60fc844888eb07dc0418068821f264c4ca847708e903e60fc8131021e03e21efc92508190f6e0fb83da84d70f7c54341b1834e06c2116c22b045a09aa0fdc52703f5012635a8193187a30ec2e385c10a72038454240438092010c1594045808a012c1594573950a) (q (ReplayFast.packedGroup 6 0x20454a803f0baa2a340d388d702a200fc0f288d7152a16dc2ea8a910b560e04546848701d210b40d38723046a081418082f510ba06841f58a43082601b415782b500ca14840148025038e07c40c684d90b6615a403980b1009607bc020834f0d390546507815107d504e619281390baa16ac18386f9152a2a342db8487064a069c0f28a0f165a290c0c481b102a21c7209cca0f037a1c6438d8413041204e20b0c161151d06f654687270362248c54341b1951e1c9439081f309c61f1c4fa89ef08a623dc5504189951e137419d871d02c3140c07b85a682a3104c09cca87055e2c443f1885081d302bc074403f952a069c546803f0102038c54340ad8bfa26644a740818e461a8203ac0e3150d01163e6823c807f020454a81a7151a2a4452785b709c200fc17d83b1150e0a3c03180e2807f2a540d38a4f0b6e02043b28a8d035e06b4548803f150e2a540d380810eca2a3402284130e0a1c44288851701c62a4452784e101d201d417082af141e1f8c42a4075949e138411a8307151a0cf450784c10976215423287e312ce1f740f585ef06ce0d942d18a890272060c336869d0a4200ec108821b105d011654a81a7151a038c30c81b0807f16ac1d8830d062a17ac543816108261c1438885110a2e038c5478a4f09c22a34102823501d210c4216818d09b216cc2b48073046e02b4012803f0a42019402282b303de01d40de815080c72a3410287230bfa062426c85b30ad201cc05680a9007e00941b1852100c60a5a147c9f1151a0a3c3e6823d105a2284486803b015207640e9858b0427180454441bd89760cf20c6c5ff0bf22a2408f86bf0379058654381a7151a0584071418983a62a240ec84d71519058630c81b081c7283c33b868881032a540d38a8d09ba1dc415d877108262a5454684dd0eca2a4452784e101020bec1d88a870a220cec33f8205046a17f403984d90ad202a40568025007e14841b18065056502063b88a950e22104c54684dd10b621744308765035e06b454885b709c2058454a84e10b6e1dc40d781ad15220bd418080810bd60b8c18a8a870a2203a4216877881031d943b88081082606240408a9106020bd454a84e10b6e104c18a82e1150e144428b80e9085a038c09c86bf153e283c42587e30fba14a454481d307a6060434e814b005e0d6c07540e395220b841838a9509c216dc07181f50a42283c42589730fc6279c159821113f2203c4fd835b04262a2422981d3023e0b5432e814a81c70cec54a8a8d141e119442587dd01c607aa0c4c38103120aba0b0c5ab07620c3418a85eb150e144428b833b040a03a4218842d046a29245078a4302a2023c0fa84bb0a420cc4032897305660584547839f13f2203c544845308f20b54167818d046d05864f389eb0a5202fc544846902c204e426c86bf0bfe06f215dc71b0c320cec2888a8684132a1c2888619067506f654f83d30302052a0b0c161037a2a820c6c03503dd054650784e1046a10b42188a8f151a11940a88465046a10b42188a8d000207ac2f7836706ca2a2409c86bf153e0f4c0c0814b06bd05462908029004a009c35f8a9f0576071c546896912fe0f9c1c7884b097e06341c6815104121a744fd83d30bf21bbc4f386610b450aee11b85b30bde04fc0f587dd131508de0398505015108d654681d903a613642fc8a8883131f8c19840eb84221482071c5ef06c9038661e8c3b01c2038c0f740e98dca2a32040c30715220c0417a8a9509c216dc547871108262a3426e81af035a20dc41f84c1010220dc1838a9106020bd454a84e10b6e2a3c3888a8d062a0b8454385110a2e12ec19d8773085a1de407481390d7e2a7c23280eb151e1f32075c78113e103a654384bb107e0b245464081870201b415782b50bd60194040852103ea00a401286bf150e144428b8581097e0cec3c1877308ca0aec5478a8d031a262c11a813f046e13642d980eb05a2076403985050162012c07482dd0312227434e89f90f010aee54f81f10576071c4c581d907151e0e54385110676145c41f871105922a321c5c13f09b106364b48385071605cc0c0818d151217e42d142bb83e20fe415d4781827220a4230803b0a522a240e981810d391de609b86bf07872a7c1f183c307811dce4f887cd091a17f44a842c988ca279c16481eb0bde16723b8ca95034e2a3426e871d165a1c623b2c765152a069c5468a910ee62a340d382fb151e29343b847738b560aa42db8487149a1dc438c8a8f0e4a10a437247718e321c9439181f306461f5447047658a3a2a1a3adc72715411d5e7148e3e80d701ac2d04751826e070a026c04d0cd91d3e54882ff0762093412485208e9b0cec0f987d510a9180e17d83b08b4b1f2441640df8b26033c2cb40db872a07640e980d7151207dc06f80db03ce162c0988603087a1694311871281af07640e98a89094627e438f843301ae1f04294848a8e971904749873f0e933a943a2ceb91d951d063f08a0f10a91cfe30285fb074a1594163840104cd1cf63ed87c3126e118239cc72503e51cd639282028e670e04398c255049e1482396ca910b562bc41d8471f89461c7a395c4b7142a214238fc9f90e1f20ac59f882c8e1b13ec2784451897e1142384c33b03e61f2411e4701834e2a3c38086f5064a0c8c58c85a90f8e07cc383c7250a2a1c62380ca51163e) (ReplayFast.packedGroup 6 0x378a3cdc4bf1432212a039c07315191e56124824d03cd0ba654882fb05d114be2978a908b8330f42e08c3a85772a3c704843905751e4e0f481ca8f1f11cc76547878eee164a3c1c22f047a09f422e82ad0aee32ba3c0c2791baa36e46e047158e2a2ce438947798ff61ffc0f546cf8d9e2a323b9c7250a221c5a3adc7fd13cd0b6e548824b05fe0b92144c9f113d5002e11e82db051232b43b8875b00150a26144800a8ee3086c64c42a79d0e2504744423d98be175c630422f845e08f454284a7054d036e72e8e5b01b61d9648a8a848eb7090411f46e78dce2a3a3a8c57719351d2e0ec82130b1503b607680e509511cce54a844707ed1cbe209851d05651c863de87d308c110ee21d898c8c0708c418982b886cf07ac232861f06cd02e63018a90816f02e405b84a88d0b07cc34287c9033a20c238fca850b7612843748711962a14ea380c5bd0b7e2a82379c87113de20c2374c6e915091bbe54385b90a221612360c5af162a170a355ca8703e612d424246a39516285425f8245098d1a8654385b90a22161a34dc3130baa0cec03686888cfb0fbc1e04679905e20c425389fb0289199e28b83da8cc32a143bb84a506ed17fe1898a1501d1170e54687230cf916be54687230bfa13622d4c7e113210dd65448a030c020dd22d3ca850b7a1dd419045a58eea1df41bc456d951212944fc852907c915a650a84bf1095135e4158191105111e63bf8777038e047c544413d8b1604f42da4471950e12d422b446b806600b208bca8d022e1bca068c0d501a215ba22bca870a3a0e6a1c4c3891515114e3ee81ea8237046c2ab406b80f201aa21dc18f1309109e0e9812b038d0ff6548825307a70c4c17143bf896a2a1a1cfc33b0b4a07ca032c33b00c9018e7008e171c52018a1c7c33b03e61f24418404b809620c21c6c1e90ea10d9635581f286c70934124818c864b1efc23040f181fe03c423543078a220e6a170ceb51d8d062e661818b19890b7668b872f1a310b560aa869c85a32a34392850304d10b2621d820c85773844147ce251c7509a654685b3164616d2111c33b09ba115a107c223041e09a2127c5c306f1084e0e98213151908f6153803b045d08de66186c1198908d676089b51d85086e66181831989082671882d51c6500d654481ef0cba00d434e41e5951a2a240ec82350bf2053c2cb41d79d423ad206cc0d91515074666186bd198906f66778cf68363217c38f41a59c6211c471941a38f9a27c437b41a18f8211820cfc3fd1515065612a824f03cd06360d181a503cd06264278b4510a1058625a884e82a3074c08f81c68273330c35a8cc481c735f43e88d7e81b7396c1838e5c81af1f344ad407583ae074454f403f95222a5401f8075152a2a4406b83130e65035e01f809b152a025c19d806d0b561d3c54882fb060e2a3c37640758b8a108452780750e5a0c4c1c08255049e121c0718a8d05fe0c1c17d8a8f072a036c06b870d0a2e2a1a071ca8b0d8e036203aca9100ea0bfc2d5885f00d903663108a11092603242d74075812e026c19d806d0df22a3c04d80970676283c38f8a8903a60e5454584b70d8e124a036c5d5067a12d454340638c6a179c31b8e530c720c243a540418e421d6a01fca95152200fc396831305fe0bec1c08255049e1cc418386670b8a10842238a4f151a2a3c243808100da0e54545862114221c6c389872503e6018c3e380d9130d00fe54a8a91007e0bfc3a785ab076217142ea8041049a09243334041888e2a1c5278a8d141e020433b81f30fae21540ce898f126100fe5468a95007e17142268a4f0842020403a8a0f0102121c54882fb060e2a3c0208a8f03b2074c33c8a8913f2138a020c395038a2a2c32b862102721a6c38d8381097a1c9439381b1077e07cc34481bf032a01042b640758b56175403a40d9833e114a036ca8f03b2074c33c8a8903e627e43e388310332114a032c1f309c61f1c025cb0d105d010627d8464807f00fc0208a8b152a069c5468a150096111c52781390c421be42d5871b0e262a3c183872509ba07cc3e387d7105e21444c38985016e067c23280d90b51012e01f8a8b142a2a5454681a700da04e437c85ab151e01b454a8a8d0b6e121c01f8a8b142a01040d38a9105f60c1c025870101c6019438c87250e4e06c40f9806310aa248c543413981d22a1c26e86a281c7137419d81610e3101b654685b7090e00fc5458a1500822a4407184dd01d21be42d5806d151d038e54a8a8d007e01040d38139152a2a3401f8041034e038c54a8a8d0b6e121c01f8a8b142a01040d38a9105f60c1c380804b165a019438e40e38b5617540718a8682732a3c37c85d501c62a1a074c5d5109e12fc543406d8e4a07cc39384dd05f60c1c0d8806303ca2152032c41302c20ad40f988ff084d018e3e3818708a5012e2ea8a87097e213c19d85030986169a020ca8b152a069c54687230dea293c2708235150e010454a8a91151e0bec03183b080832a2c50a86150d722a3428b84bf08de155c32b82450caa18fc35a80010ee62a2434e802f0a4100fe54a81a7151a00fc0208a4f0102012c5078a8d0e4a13740f987d710a22c44543404b8e32012c0d38a8d067619dc543404b809619dc543404b941e07cc3eb88510b3e2a1a020ca95007e17542d583070df22a340d385b7090e04e454a8a8d034e)))) (q (q (ReplayFast.packedGroup 6 0x22ee01d8039105d219e6f784e71bc2378c4368dc110ce22e63f288b78536348469a48b185761fe2457c5b30bae051243dc55310f50a6e31d829a8a1318ec28442b18c760ac2307c63b0c1d09d631d8274851b18ec14645398c7614e2165c63b05950a9e15381ee8b93194c3c885c8915b283c4f542b5856a0acc2ea87e310a9194675682d71d72194431b88ab88e63b2a454c1e90385229e3cb86210a221c52023c2b9008e0aba451c4a51511228619e83bf0d111e7e54480390f3d227e49c8824837b349424c854f03791ee60e3843f0f71128e19d84e309461c3a39bc73715191b0e66186c3198912ae54584bf0f2212aa436cde110da378a010c0df0042165a44ec98516a2261a44dc1df0a4e072a44cc61f0b39225e542860d16121a3a393ca430e4e1c5a31dcd4303be350211fc63b047e224c65b423f847e3342449ccc3198a32bc56f8cac9123151434a488f8c021f34446c94f16a22542441c5c70b9a07ca08aca850a822a1a073c0e7022a07aa440c4bb03d513e64a98b4112ad06062a3854903d505f60c0817d153d13c627c84f08ff72a4418987fa90ff326c2728a89199a333c10d8cad081521f60e9843f887e071a3fdca91048e1fea43dc13d03e50f86527844713090f1e1e383e090eb2a2c122846e90e72a2c25f87ae90e314443fe869a90df1c94391869a90a7149c0f48718908338ec71e854b1c3a176a245ca89093e122a413ca1106ca18fc354481f8c4228444c2448b8192122a224c08f08910e8623f83a085fb0bf454f47fb85ee0bb236fc7c30dbd18363068a848f5f2a2c3cb84928c1b14042dc848088af2a1c48f8456889314a422446098c1a182468b8d191a1e2b9468147ad867e10d42e540ff8a7603fc2b8467f984e2ffc107463987fe2a845188952881319fc54642d988120b62185c30b05b10b36185863885370a6c166463b847e334a16cc7ad0c750b5e3d68ea6840f081c71b8e5081c70b5c07182d91b951dfe16b8dc68ef70b5c6e24207840e1eba184ce550611067e510819e83bf1dec546877f03be2a123bdca890ef62a323d4c09b104d1e9e2468840826b150409a41e583a607923c2c90d10a516c62d88a8c8427026c3d341a18ff606820ecc1d303b2084c2c946c18d822a3223cc76908f103a618980e880db0c4c036473d90061cf2363c6530d8d16f62a087850b7a11a22f6c6d309f617b2285c8050f510cde04a881e84570cdc11584da89e71b4c28584f30bd921ae243842489cb181c27248698a4e1e340e3486593f2135a431c7cd13e220a2430c5d50b55214e282885290af128441748538f9a28ec45948499ca60c22423c4bf08dd21164a08420908307ac122861b0d96209241dca8d008a28ec33f483793f2129441448278ce617f44a948258bee16723d4c4b90f510f6e27c83da8b1b28e42c648238a4e07222d8c5ef0e4616c2410c81f03d50cfe19f834103cd1fae54687eb0b151d2e546877b0c021fac3a5481f812202343658366902f12342474815881218e2407c27d055a117410d8cac901b11cc763480b9c761fe63d78e4f040d1fde5428329161212021b2c6ad06c900860ad81f2803f008400f80e1150a170454347f58f1a2a1a2efcde115e6378a175c5df05d51fce25f884e8fe3196449f89e086631f841984287941e0a1a3f7c1270252079a3f6c60113e625423f5cb3909591fa6681854f1a1634823c3ca89094a1e1a3a4c5fb0f5a1d223f3cecb0bf518f654687770a9914d6546872304d1126669385351a06342a215c44d08550d161a28668874312f431e849905550e767608ec3073a0e823f2cd170e6e34623edca8903a6051a3eac7ad1d490876547821d0f7d1f3e2eb894e8f7f2a3c14c8abf0525090e4c78b2b131101ce03982428007000c16781ee8f7b1f7c23047bb93f227b23dcc5270e351db62eb8148872f1d9c3b68146818303040b883968f6f14cc6f547b58f9a27c441886ed033207ca0cdca95034e0c7a0c9ccc3198a064c0cd81ee890716e4241405b828a016c0a347b3951218044f9859287932a5421a83c88f1f00cc09481448e7f083c61345518a92191c25d869285471f0c15142a7840a07ca120c73503e5036e2a88ebb0ca21e3c39f40638aa2036c1538df11c0637ac031423d847a32bc5458a891936086c1208cb7199918de2a8873e8813036c31b42eb854e036c175422f847a0a9c06d822f01c6102475b420781b6081a303c23d0c0d1426071850884ef08f4071822f04ee375a166c0e305990b5e07182d68c4b038c31247b1847a0902114c22f047a08a211fc23d047d0a3611e80e3045e0a3229cc22f047a038c29c4507847a08bc283432b847a08bc19543dd845e038c11e83dc859708bc11e80e3059637f222cc22f047a1162156c23d045e0ab213ec23d045e09f2107c23d045e083a169c23d045e0b4c68642e7847a038c11782e68c0b154430244438aa2110a275c55109d517ee2a885fa8c770a9c31d4639854e18e2184c0db06110c2e06d8e5906151ebe1538e908f5b0a9c74947ab8a8615140f545ad9226163209ac7690b5904c6098813503cd1ea629f86550d291e9e543809f0966121239bc73b0e6e07ca3d2ca8d0d921e8e392823a8f4307cc33987d713151e7e54481d3025605122d6c7910ca61d820d0c7dd0341122e54485ad164a122a13dcde104f6) (q (ReplayFast.packedGroup 6 0xf64988621135a1fd401e81df0722071c293879f0d7a1484108822d132e26841c0479f83be26a40228725061e1ee235eca8b0c422a3451d803308d605140a384c10bae155c2d9831d0d7a1b8a01ec931151a28ec360850507560ee4507858b0aa6175c30089a90f421e7c488803c935b24541d8489f8c9e186c44f49ab952a111c33485cf8a421712075c24300ee2a545468a3b0a0a1f141da83ab076e0ee4507867d1262078c4d5852708f2162c11d85530bae18042e789a90fc6269407549ab80ee0eac1db83b912621f145468a3b0d8226ac0ef839108f20554543814b07be175c18e86a09357283c1db83ab076a01dc54a87c504860ee433e8a8d1476078c49886c10a0a162c2a985d70c0226a44d28521042208b44cb89a1070126a651d890d0ffa269e37686e4934b00cc23581590291268e1da819a924f0edc189840c8feb141429281c9038a171429381df149e1c6c16085710876033437144f18a3613c2121c7c507560edc1dc8243151a141451d87690b16175c30081b907620514052892684871f1454a83b5076e10842e28487151a1b043b489a30ca61e2c3b089d30702111c52782430fe9268e1da83ab076e0ee45078a8b0cfa24c452786ab0feb0e043fa89a18baa1a824bec45912f91f164988a8d13422a2c3678a95076a283c2e286c90392237c36686210a4e1f743d384bd10e917a63e285e893432a3451d83ab07721b3c36481e3951a141429281c9038a077c3f5890d03c524962828924933f11ac016899d894e264648687cd1051261e491891b07fd261610481ef059f38c41678e32930327c43fe89ec92fb11743a8878292f724840044977921a0cec02246ab813e02cc37446a18d421aaa001ce311c66082400181a492e3026c05786e88a131f2c28444618f8a1f74230418f831e0f1a35ac6b50d7a07ca2c2c0b3015e120c2c28b110d4125ae58e85848dd319cc4c7844f0fae18640f946db926227c43e686e912a21abc36d86b692cf293414349638c32113a4b0c70f0942138a244c90d151a14141bb84a1027a0e2c47187c7078e061c459411b891212b40a7811a92bf1df43ba8aa0928b1fdc24084a70289242e48581f280ef01dc548491d92761762481c1550295228648181ea90e3175c0a540858676228203bca95010a069c54686cf076e283c4a2895f076a0ee41db891d010a1b3c54a81a7141e0f8c1f988db150e23dc3fe8a8d00ee23dc54a8a4f0b9610c454f830d070101de1d8838100ee21bc54f81d510d22584040887092c3214c38c878d038d257e543895d951618843fe83df0f2e12fc1b88677067a1f7419d8875129f145c1f54945876e0c4c1c0442d8102088a1e3c85116222152187ca4914861692042c3b5121a24741d583b70772283c21085c5090e2a3428285250392071429381df128a0ee40e281c900ba2a541da84210b8a0214218842d076e0f1c54f830f070125163fe88d5149e1fac0f18a8715160ddc45383df097e1284244868883c707140ef8155150e19841bb84a70ed9073e0e781e30395239e25d86948ccf1b3433348db839e078c0e348cd8fba15a2382c4391c0d08b63f1898b165a08b2381c7050e0626122b2c4bd0d2908be1178ec688031594200453991b62ffc6088a85150e309c2e08538901f236c466465191ce19423c1c8db17fe203a06dc8e701b5018e6fb88e700c518ee46d8bff0f0518de4738636845f37dc46d8bff0c7608ba2eccdf70bb109de46d8bff0c7609da316cdf70c5910466fb841084532ffc114493b97fe236c29c450797fe236c283432b97fe236c19543dd9bee236c5ff863b07b911665ff8458855b2ffc46d82ac841f2ffc107445d91b61172169c8db17fe0b4a005c8db001633a468042e79bee236c5ff863b05cd0e9647383a48803239c200492f9bee3802496c8db19c924ae46d8ce2925337dc7014927921a129c2b84925921a1b8248eca8d0a0a1b243b4823b0ffa2a441db8a0f10de0e02485c7d712161a2248bc9df13b61d82488c0cd0ae1242e5888850920f247c25a874c9207119430f898491fb247c25d884a91f7128424d81f308ca10ea47bca95085a11042db48f5949a24c43f0898e86a312c41a8837891e32a542db8ae3084122f62a084830af51ce630b899911791b8e391873885972a1c2a0891f0dc61aaa146c8db1bee2ffc14685d90bbe0b2a476c18d0be91f3e2eb895316a61f3a475c4f50a1b143414d45df8bbe3732473cf11149e3c4a24ccd110931238e546885910be0cec27f838b820a0b061948b0b0641057e0af838a81ab0b0406a8b4d105d237e2238a4f103d049632b8125151504162c581050b69237654787c71191236e66c86cf19b5236654a84350841235e54882ff0761235654a844d11872a5446185c48487090c54348d38f222a1a121c4bf0485147e3ea8eb8882b27e420a4509932e2562041c51f0a1101a6041806891a3176c17542b7856e2b2415c48cd97fe15dc5448193003e203a121c5d5062628643eb8243033a213213ecbff150e309c2e0827c8e7f2ffc39f48cb8ef63762464ca8f121a141425748c7900620140f548c593e22562461cafb084909fe13f82b88da71b4436981ea9183284449889e681f3197c07c48bf8cb2167245ec98b1692263201ec48106521fdc01e82fd83be0512179c2f305f90a9e16788ff054d) (ReplayFast.packedGroup 6 0x226430f85ef08761dcc0f945b1950a243438f85050db626f429385b0938721cc5458a8d150a141433381a10489270652788c28f83283c3fe861a853714cc14d45b18f82072a16ac6890b2e16c40f541b59512047c0da82d48aeb120c47d87210c3e07aa087ca850a0a24343e68a3b0f0a25644c9810f058212043ba84a10aea172236dca85121a1c7c28285c914761b6c33b49bd8b9204243c248cd9936233454448c193e223024ddc9ef154126e654487f5136f053451d49b5800a220a0a6c69d029a175c4a8418f8fae063c4c741918fae0f1c0cc81911165132626485568c3b2a2c25f853d0a7e0da630e897d06d126ce6088a8519362a245438c270b821e0a341c9970fae263a262c683098926c654a81a711851e8605a809f01661e824d7c2d71d710bbe189824705dd26a62a08a8693470cfc46c499f835e148419f822690e3077c3f5414f8d96053a407cc11193621c422e8005101d136e19f84da92fb09144b0c7dd0f3525763f182ae880b0554202493b99362a245458caf043620923dbc7b7125d249e6ea88409223250414448d7891a1f4a031cdcd0a66018a110c2210571063e0ce818e919b11743c180491985049e09386690fdd231669c82b088ab1a842418454915f3334495487593ca2d4c4f046698f2a19a2438cc11150a326c544845d0f0604e4274420184023312420cdeb125d08161028882904b102c22e40478cba011c0be43d387a62a423fac03b007220a22f2c5e51c750fc648683f08fa7279c59b89ea8f8b27c4498861b166e279a3e0c1df05810d9e3fe83668b4718644cc85fd0e46168a3ddc45d19f11ee618587f90ca11e7e22e84f48f1f21cc54342a79c6238cc10482a68b0b14442c2476b9b863752153c905054d132e5458245099518764038a8b08fe187443a476389ea020a03dc07b00fa052a3a2c7cd118910160448a0f08090a6e70e8d0f037a34e4158877b1a1634843148dd91a6a37bc14d89291b8218b4031cdd500c5101603e805f080a07ec0ff840e8e0b001427447038f1e2a2236ccea11c4a202a35ecd3505351aae22e8cf91a1518de71487f90c6a179c424830b0ca101e603c85a0844f089c108461b92620a22023c441008d184e32087d50e8a18da2dac931099d0fc619d8960872f1284415436792620d9c5078b3705110d9e50784ce85cb2504267420b85ca2a420f2ce131c4a21043828e3a83b71d8c3b583971542082c0be414f8c3e209206bc3f107e60f8c06b8a9500462a141da83ab076e0ee45078a910ffa0b8c2ea830d150e165c2da878d151a1b2433b81e50136186404083eb0b92293c28b88f7029e16dc15e8431153e05f40ed8367028e052c01d85d7055624fc45f42ab830207ac25d82aa86cf1ff42a883668b6b0fc42cb8a91076e008c5428a9505c6035c1da8a0f089a2a34364869f029d165e49e81a089e716d42d981df10e1125e3e689f10c35053e5468a870ffa2a2432489f90ece15440a7869b09e607ac2f985b7090e040a1f2c5ef0c2622fa0a7c5f90ece0f942cb849d029e1b4c08e4351892e0d422e4ca3b0dc912ae2fc811c85df0bfc17743f181ae2a2c32983b7141e0b8c1fe85d5150e12fc25587910b920fc42a3854906d10fc62ea846901e6034c2ea83f08d4728e45198aa08d1707ac332c5190bd90fd63e689f11476254213cc93b051a176413c8db881af035c5448023150a0ed41dc84270ffa149436783f48c3717f44ad45358a6e1762251c7c10f790e46548840d150e0c4c4ae40d781ae2a3451d40d792620edc0118a850ffa27e41dc8a8d01ae0ed45078391034214a436684fb05a214d419d83f5038e077c2c5866511ae1c3a1fac527007d07961fa868b096a0cec19e40d7951a28ec0118a8515220ee454a861b038e070c06b89c513ba276c1db81e505a21d3c1d883030945186e0118a8501ae276c1da8527007d167636586cd03d5035e36783b501ae121c21040d780462a141dc86cf038a14944e989c513ba077c546860100ee037c281867301ad13c63e5895a89db11fc47e44d3951a28ec27643bf9a2e1ca468c405d838601740e241798bfe05e42b443a1893e16ec2b943258fa60c92121c24303d50e463fe87ba848707d426942418c361672011c02315120e440118a89151a141403b422d81160e820f1c191095d041e3e684ae82031b6427840eb8a4e070a03bca8d1476015e30087ea8047008c5484053965a1aaa019ccad12fa2a2a015c5d5150e2a2c12284bf0f2e09ac24a851108fe1a8a011c0230f8a0edc015803315162a3444f8053141e277c4398a8680a72a1c1ef88cd09a100f619182408067008c3e28a9500ee0ed41d583b70772283c33e8931006610f4546850514761b040f1803d03be0e4423c852702aa059c543814b07be19dc2eb89a90b660c7423581f30a420efc108839b0fc61c0a01eca8d147614142ad858b1352175c30085f7134a148400084d1150d00ce2a08a8680570edc1898380804701dc54a8243151a28ec28287c5076a0eac1db83b9141e268c36080eb151600f40758243124e01dc54a8a8d147614143e283b507560edc1dc822d03be0e440e281ad13561ff4011803308d6051402d81470982175c080802b020e015c0294023921a27c4022899f09ba008c457422d951a14143e28a3b0aa603ac54583b7141e1ff420480e90701))) (q (ReplayFast.packedGroup 6 0x13b424d88c7127a134428e8a4d121a149c2c387150b12186434a858d0dce26fc3e387fb1051072e0e585210e62089a08bca9115120e1408f80d9141e2a345428505149a2434543851d0cce045c29f84890c3e1b2c3b987150466149c47d8598822f2a142828a870cce1474526890d0e3e119c29381170db612240fa849b09da0ddc24081df137a072c398899e88cf2a144868a870e3e1414333851d149a1c542c3861f0c32248448c88c70912128c24d83770b4e16c43be84668db7187c365871688cf1f64233898e8b0f2a1c28e8a4d0e2a161c30c848306461f6447044ed8fc213b235bc0bd03d5187621a84208a33144c10143db8a320f6a2c6ca87090625ac2424489918e128c0f5442d921a27d4216443188ba13ba216c77d0b190e1654580d9070a25040cd8a8d051e2a1a1c2ca8b0c42259a15ac8490f710abe52687df127a207a147ca4d0a3a1e5c310871481b3036454a410f851e0c2206cc10f151a1b2406c413d856a21d206cca87027a2a2435b869f01b106860a58ab30291036654680d9021e2a443fe861d0d6e0fec0d0423d847a24aa0d0c78d0342283c1c28597085a1e3433b87d308620abc4c183c6885b25e44ba842d078d0abe3c684470fa6122421882af078e104c4bf87148db300ec38746b78c3a283c439465b90fe24aa30ec10f151a06842cb82bc8bdb37b4497456b84de0f4a15ac9f10cb2196c46388d6827b03640878a91150a243454687690a0a283c51d856b13e22a5422386030ffa1f4c49c89370f5615c424d86d3091a04f447182b50e19043e0878a9484bf153c690404f951632bc10d828c80732a4454482ff0072082c12f8795009e0512235c79508d516c624184d1090100ae28b802a8b3311e41bb4523882609aa0a6ca891282197c01789f10f9a28ec0a6407b95122a140e98a0f12820cd41a389f10f9a28ec2678951024a175c29181c700f600bc04489b70806017c20781ff03f515d6543879704d515ae4928af50f090ad620982b4897b11744668cc4840b30f461d820501c1043e06c837b03362a4406c837b151a2a245078a870ffa165c25e811f021e074c29288690d9e00fa087c447150e2a3454287fd0c3624c451d89250b8a10a444c810e8a8b0c3454f44bd951621cc3cb824509f61b34333803f150909ee22385c5035a06bc3ca846b1355000e70e800304f638fc6f58849125e1f5470886d901b5124e0a3876d10e112262ea869b08620f94440833c8863206c19d83e5055508360ca83d283bb0f54218830103ba083206cc7fd141e03643e241a18a2e17b206cc0d9151a2a2450781d30342122436786cd0a4a07241ca8465024a149c54584bd092512260d0894101b21ff4544848902a2149c01f44898ffa2a1c54589410f2e00fa0d0ca8901b2074c0d086cf0a4a0e540928a8b0ffa23020d0ca8901b2074c5488a8d141e068408f839502a2055443e8a870a4e19dc54a81af0ffa1014094833f007d068654480d90342074c21f812515161ff446044058ffa2a240e985c913e21f3404d89b90d3609c216aca3b134d06865438a8d1522036454a87fd1516188450787970cee10140d08129035e2a2c3cb833f007d04a654481d3025200bc16a41a18ffa2a2c2e4809b09661a6c2ab8271019e0682202c6c711810b5634e8405038d06863fe85c913e21f3442f8832822f1b8c37f86fd0875036606c8a85141e045c3af85450eba150c0c84117951a2a1406c87690a0a24342b8849b022e11943338a86822f03645078a91022e2a1a0c8c4650ad5045e5468a95150a24342bc87690a0a15c42508117034e2a3446a89bc822f2a34542890d0af21da435b85050ae212844de849b0d922a54333878d022e273c3fe84890fa60b545198a3913de248c3804117951a199c24d88c3149e02043fe857481b32a142d880d9127a24fc2688a8681b32a1c2d88a91141e03643678a85151a243454a87fd034e273c2cb84d10c3e1c9c0c88a3314721b6c33b87890b2a16643ce884e81b32a245078a8d150a07242938505121a1ff406c8a950a4e11340f486e10e5a16ac2ea861c81b3045c06c8487084a293c39087c10d9606842684117950a1ff40e48527151a14144868a0f01b2045c36581a109a1045e54685050cee17244618a4f022e1c840f948998d9e2a144868a8d152a1ff44e7859709a2187c3938190909f0de44274191951a14140c88a8d0dc621ec2d985ef022207cc44c88728e4f2a14282890d0136025c250885f096a1a6c1bb833d0a5e1df43ba85911236248c1f8872713751f0633b808103e503660e48527150a12841bb81df038a0e5409280d88e4310ec390861f09a116c649885b1150d1b86282890d084a0a2c37045b1941e1ff44ea8a8d152a16c40d386cf141e2a443e089c3150a24344ec86db11321ada4eac9e713e1273e18987310819271e58d8232821f27c408748998cee149c23c46db951a2a144868a3b0f0a1b043da869b0a5d043e542890d0e3e141436d89bd03c20b043be810e8b632a2450789c3023e2a34542890d0e3e14142d881e90396077c16088d5137916c65468a0f15121f044e1811f0b622a142828667121a1c7c4618a4f11322a2408f85b11186293c54285050cce243438f8a0f13b207140ef82c10ae21adc24d85750c3226343394899913207140ef8571093606840f548998d96) (q (ReplayFast.packedGroup 6 0x1ee1db82e280030004367838280bf243424d83a6804b0b942e2400181ee2a140008a95033e2a2c012894115fa133c3a786c6804b1d3c20f400181ee2a1454a819f151600044a08afd0692133c36381af151a083403d400181ee2a1454880d9152a2a2c00087fd0ad62a241db84270ba20d141718527151a119c29085d5150e07d425f856901da0842000c6e113e21f345468a8b033e2a143fe856b1512074c31085b51262195c0e383910a4e00040448a8d004a26dc03e805f0806103c0ff81fa80031484000824501ca037438e872510de09c441d421182d607aa093c1af035a14843ca821081ef2a5454580d9033e008c54880f71282133c32b8a8d0a0a28ec3fe89f10f9a2434093852f150e15d407485110811049e02286ed107620a442c887b0ab2077c0e3852701f103de3fe84470f9a2a2c54486e10b962a340d781ad090e141407b8a8d0a0a172c24387fd13e21f3448688850d121e5402286ed107620a442c84dd10f615841018511150d03de46480f7088e172c24386e1035e049c13d84c10a5e2a1c3cb85d50de103de54685050ffa243454580450dda20ec42c84dd10f603dc48085a50f321c64596871c8e4f149c0e446f181d2130c204445199ee1fa206cc0d90de22a2c2288a868de309bc39346d18ffa0fc2266c8c7099910ee4c6843b0de207ca06cc0d901ad148e68186d085070a0c15c8523056512f65438c2709791c9e13982e28e432a141bb84a112151c3612c870c84d31ca41344003902a000a387ca8d0e461b2c2f785b2807b00f406b470d8a421492383c5170951114648f84508dff1f8448f879a8a1b153c28646fd8676242a344c5b70516082a31bc33b0d1212d419e43099c760c221ecc9fd1326256216ec2dd09d10c463bf8dd885bf38f418442c78a0223a445942678bb2169c0f28636823b1b24371811c83fb14143b487ea82ab13bc12f414d8d921b8c37d413d858e099a029c0530f4102de3f486bc815730f44418c3a80c31ac43598aa0807b04f401e8b3713e2283c06c87590ebe1d4c54681290ffa1f4c49b8939091a2a1c28e891f016e0aaa01ec0d9022e2a24548803d03a61bfc36781af151a2a1c3fe8061023e05440aa8869029a00fa030c6fd0e9e2a1c54681af034e1b3c545879714762a240e989f1141e00fc4a08347066a197c3f781cb005e071c0a685d701560224030807d028a07ec0fe82df06220f6420183010e591bfe544803d13e2283c08b8525024a1ff44f389410dc11bf6367890d0e9e1bfa01eca910f9a0364542890d007a1b3c0d781ad151a1ff41c285050dfa0bdc3ca83b0807b2a2406c8a85151a1e144728a8d0a0a28ec38381df0fd617f401e438387060dec2e24707872a1b6c545470195fe108237eca8d147622cc2e186fc8dff2a3451d87850d821bf647487b4896324dc25846e7841e102a36bc6cd0f4d19966ec86119bde1662238ca8d0a0a28ec36d8a8b150e07241ca852703be115c3f584bb0bee184201ec505150e1474241803d150e247c2388527039118460f5847f09610f6e08f8792827b036450783db0ffa04f45468665150d0f6e5448a0f07b618443fe89110ffa074c0e385270a4a1b3c01f4611824a1ff443a43db822e03645078a85121a1f344f88a8d147614143c288e907b61ff448886110d9e10242e18189106603141914611888e17121edca0f070a27c41fd8a8b0c2219543fe8911102e1b5c36783db150d1b5e210828b0e5918463fe88748be324e436b85f10c2222fa370c4470b8914de42085ed10da14dc3f280828db72a1c25f879708ad1b465468ced0a9e1d8a2aecdb90a8502c62d38e28815702c405585e300e61572333ca3b10be137441a86fb1316140c339462d9c5638fa312ca4b12f5150e2878533108104062a1810084030804661460f99861ad4662460d95220c4c2064121951204844d24585939e2a4207cc585150d004e0d6801301f10f9649f86d107c917a63ff853f11cd038e30780e284eb09d407145bd8c1e18921d2c2750c490b1e1d282c68b6324a431645a79252385a2ccc9291c2908fe11f892c856334ec158458d999e24aa2c3c94515090e2e1c58a8488ab115454344f393462a52106c20d152109a613484f28aa31eb454a4227844e2a4228dc28515210e861d08a8488c324cc23044b190ee17a2116c08d045911260458448891302bc3d443338666048c1e6867c829f24d40a744678d96227a202c4f70ccd0e164928a8e85830b0454240d5819a035215dc7ff0aa1093e2de8a8683f31b5c49a861f03f107960f282ba81cf02fc0734117951a036408b8a0f070a119c52e8a5f150e165c3f087fd123e0f1c47e8665080a212c42f86d308ca0f9448383230a26140c25888e1040629041274467870a036408b85970fc21ff450787f1150e101647e868a870b09bc1e940e1987a30ec4da80e0844f0bec39641ab8c3e259a0d4c1a903561e52094c51b0e19045e5448385022e04a434f8a9482532a5406c8a4d1512045c0e98385023e283c5438a910a4a054443486cf151a05543838931080a06bc3678129067e1ff401f41cb93e21f344a84117952a0e1408b8a89023e10f208bca9501b20e145488117150a2a244a08a8d0a0a24f449f890d023e283c54384d10cce1c7c23281f5093613b41bb84810c1a077c0e58a0f150e24fc282866708ca) (ReplayFast.packedGroup 6 0xf40498e97147602c454680931d2e2a5401e8d2d1512000410d8c9b0cfe13944578d030f6208fc67e8d0f037a23146768cf70fd21af43bf800b0c12038c03183fb1b9a376431383ef1da6047c0cf800310ee21e41228caf1276148c6e184e71baa16c403f400395122a54000811f033e2a140498e971a5a086c64d867f09ca22bc68187b1047e33f468781bd118a2a346768cf70fd21af43bf800b0c12038c03183fb1b9a376431389b30a46370c2738dd50b62236c1bd8002816336e43e689f10ffa14cc6e088671baa16c477f88410b4e02c42a5887710f218c412288151276148c0728e131c5638fc42487d501b63a843fc8e3b0bba381c445882901760c6c2468111039502c66968a890436326c33f84e5115e340c3d8823f19fa343c0de88c5151a33b467b87e90d7a1dfc005860901c60fec6e68dd90c4e342c6dc88670b6237041f78ed31c8e387408b8523127605a40a889b280ff3bfc43c854b150a2a44546854f19da37347238d2d19362a244678539150e17b407785a71c2618c471588151c7e21243ea80db1d421fe471d85dd1c0e1ff428d88fd049a0924246852108e1000e5488eff088e3874546850514760fbc76983f907ce2b4c723811f0dc209ec2db86cf035a06bc0b381590d821e5423c851b041608ec3f58e0705e61ca42eb859900fe105c71486350005024e5468a3b00c62a5419a803d00022a2408f844701261f344f887fd01621f345468a3b15220fec544811f0a4a05443678527036a1fd4444890f08ee170c06e40b1950a141448680450dda20a442c84a70dc216dc367835f06b20bf443d409381ee2a4201eca950079018e031827304de0e02031c93101ae018c43b88790fc2030c0d581eb08fe02ec05e87cd13e20e9c425890f10c1018e0498a8d147624c45448001023e02c46968a890002086c64d8a950cfe13944578d030f6208fc67e8d0f037a23145468ced19ee1fa435e877f00161824071809308e63a5c7568e47023e067c54289b30046148c7698dc31dfe018a058c0b1039627c43fe85d713d6008c1d58a8503a6240c2134093812609cc137838081271ff406b809310ee21e452687e1114223f454340939a5a2a24000821b19362a5433f84e5115e340c3d8823f19fa343c0de88c5151a33b467b87e90d7a1dfc0498db91b82139c2998dcd1baa21042d3800b0c12038c6ed86270b62391c70e8e290c6a3bfc0f28ed301b2148c49d816902a226ca0f2ca91023e0f8c1f98023076a01ec54288f7061a077436240b19a5a2a2410d8c9b0cfe13944578d030f6208fc67e8d0f037a23145468ced19ee1fa435e877f1b723704273800b0c12038c6ed86270b62391c4ee8eff1da602c4291893b02d205444d9409395122a5406b8001023e067c5428023012609cc29740939da624c477f87fd0125030e43b8879149a1f8445080c3017a07ea049ca8d14762a24548811f033e2a143e68093169e21dc43c87e1035623240f582f7017a0842049cd2d1512086c64d867f09ca22bc68187b1047e33f468781bd118a2a346768cf70fd21af43bf800b0c12038c6e68dd90c4e14cc6f785b1023e067c542890d00a628ec282854f1c8e387454389b30a46370c6ea88410b4e38a431a85e710920c2c32887f903ca176429c8caf0d221a3432a864f03fe024c0b5817512fa262c1e389c1061e252c367866683ff2a1c5428a8d09a21b5c38f80f903fd0846430884a83ff170c0f941fb9096175429741f58106153c54641179b72150c07285a703ca38a43fc86350bce3a8440a88490faa036a06bc0d7022d074654685070a9e020a07bca95088e2a2408f833507ae230c115827b0b6e1484013835f0241018e2738ddb0c4e16c470e806281df14cc2ec40dd810a19dc54340b19c3a36e406c8543016218ca06ccdb90a8603942d381e51c52179c15a400181ba00043648a8c80032a2406c800101ba03dc5458ed301de28746568a8d0d9607d4546854f1a06326c3d8823f19da33ec6878d250016182c69688c501c63bfc54486cf01de28743108ead196e195c1228525055e05d4542870b13821cfc74b840b08e6163467b81d115220c4c137838083a3391c0e885750a5d07d649884cc83a337346818db9053503de01183b9150a03dc3648a8c81ef1b3c29240f58f9a20a206ec0dd15162874329878e81131c4c044871a81bb03745458a1d10e62a1a06eca8b0002287406c8cad1512195c54a80dd1da61954327831b1dfe03d40cf80f681eb2a2c65680d90002037476980f5151a2a2c50e826f072103de54389b319361ec465b8c27041e102c2c68d03047e33f468781bd0016182469688c501c61e5c5488e1d1c8e2a34676854f0cee33dc3f486bd0efe148c6e184e71bb6189c2d880f7048e183207bcced193637346ea8dcd150e1ff429980f7108214e4133419f8e9e149207ac0f50f2e2a1a07ac7fd0caa193c18d8e1d1dfe2a1c61384bf01ea1754076897c81ef04e40e886fc81eb36e46968d0319361ec411f800b151a153c30583a50a6637343158ced19f6343c69288c50ef637646f785b11c8e32dc107840b0b1a33dc3f486bd1b82375442085a71c5218d42f38849061619443fc81e501ca148c22e880f0272074437c81a50bc903966e685330a6903765468a8b143a0edc1c8408981ea10ea000ca8b0002067c543865310e5))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa40c18147005e26ca228c44f0cb619fa133c26710be128429d434b8ffa0d2c1078c268697196c06d8521089e24ec1a586531181113e69684510d7904363ee810c85372a442f582e2830332dc457410d950e060438381ea81eb2a345478a3b15220bfc1d8818b13e2072c37680f50d5e0a6c281823b021a12ba17fca910f2a0bfc1d840db951a33b406d81a709cd0f6e0d383da823304640ad844e8ccb25040cd4659894a2192328ca95088e0cd421445378a1e14da323cd0f1a49190e54a84470b9514e66e68533124d14de29c85368c77293c4988a11131915ae50a856a8c2f185c50586b30d51164e12985928af714142bd4471949e1f021bdc37b08e118d633980bc880f101c54a4625952a111c2e2461f8ffa18da10ac215018517ce4cb85f28c3b0c7c54a45f393321a82258c4b5096117b63e183908a8b151454445e5819621522ecc7690999170e30c8999126226222d6ca89094a166a2d0c7c903e5146648f87408203293408088a08a03140428c459390021f122c3c959164e25522b9c6010d0115c632c814e8adf27ec357456b908e2a2a2a9c4ff0581152e50186010f0d152630e8a94865b10d419640f7803e08dc38280f687531f741d183a88a8f0f2c01183c08a8b12942c945198b7223a428c454386260bb214ac49b10c5059e546876702cd01c65478071052914ee5a0882a8a73177c42045318baa16aa291c4c301e212ba286ca89117620c44fd8142865b111c1964407888e101a0daca850dba1ddc2828b2103690dd654484a506e90b2649887ec81d70b24075871484ab24f412a45078cee0204111890a89f7192431f812d11522a2a228c1a7151a33b422842b3941e1a0a112c225057e0aca0e3c5270f16071a276ca4f0c421c521a8c4ff06a1139e681854f11d50d46546823b06a228dc50085ac89c32a5429083c889bf2a54290843289a7001432e448f891e2a5208aca9104160bec08a44cd951a13fc3d244b190be0cf2251ca870a92151c232875d0ebe015224bca9104a61832247c34304b2096c29083e888f32594756416190be05821eac3d5152111de30089f3032d115e22b81c28663091c198447186fe05b222bc52708ad11b63fc84391c75112e32386928877201c2584433952a1c042124427949e111c44e44179512190c2c9440f89ee0b021c8c391106103f654480fd02f60682204c1230cf900ce39f8032880718ec3c18a88815702cc05780ab150d0fee2a08501121a16e4252876f0af50fe62d0861f0f1a14c215ec1df0ed20712138c43304e107fe0ff8a8c855b012c33c42ab857a0aaa12fc2ad04bd0b4e15682d28423026c1084093816a024a08ec11d15190fce51d8496876b02541da432181160c821a2c08b06890b7649982dc80c7018c548412990f204a21f4c6e11529095643b84a2809b095402643e78f3a1892080c8790201004e007801287c7062c23b42218a8a0882194c63f09a9019e19481df0b0d015650789808053019c01480548287050c54442e5949e1382019c03305c905564f9815487ab17ac05c43c5951227e425283e8876b2a2429489f907690ee642f84de8227044c35b43b785f20bc40be431995220c64176434986922a321dac5f30f0d0eae19d87fd072e1c221c8cb0b10590d2627f8552868b201415e88908643283c27642978fa20a5a0b7cad502dd0b0e4a08339141e1d6a14ac2c30529061e0c3819910990c3e02086c90ce9059e0b38a8c8607121c47842fd8ae60c8429d807303160a42179c9f1091d0b966568a8b151232642bb882485bb1f0c3de41d183a20b7404142d384be1af2053ce3d0ff1029605280a7028d052e2eb860102950b263c6871482bf040c0af81f2858f2a54223865f0b950ad60ef81d30ae10ac60e9846c84831b2c12041bd99ee34440de4057951a1ddc02b42af8baa16aa155c47f05550a6e2eb81df007619bc0a2425f8e7e181c65b88af19f20b4c12f8a8c84f72434163427392d23ab2138c95112b204fc271426790be215a108c09f094222f20ffc32b0a1906860d08a8881cb36e40724193868624420c5c3030ec903de6618cc503262a242bb8a8b031603da0fec7fd141e07ea0c6c18d115107ee3f0891f109507be1ea82c883cb0f4c1298a90836b2a1448684a50add06163fe844a81bb149c06e4169882218ba0b3c4fb09a5056611b86c303e5053651d814c82ab19cc4ab8509078900860108956829b280c4474117921a12941d340f7830a07ba077c31b0d150376311869702d901b642f806c81b733b467b8155151903660fe8a8c81af348415840c38cd2079a05ec98f165a262a05dc77b0cc902c63a3874313c1024e04d85fd0299006e49880528003283c000801b06cd01fe54284a10b7614ea03dca870f1a1a82031c2f5061a16aa00dca8d141e00043fe86c9141e24c451d8a9100f62a1c3c686770d36266424b4003894214ea000c01b12622a340018a890002018c54889311476047c0e98525150e1b3c3fe8869039616d433b85fd0d3601ea031ca850046133a00dc063000616d200cc01b0031018e54a800103ca2a2201acb4f1191007612d870c8033006400e8034807b37bc2d840038002018c1f78ed307f63734544821b193619fc27288af1a061ec411f8cfd1a1e06f400586091a5a23140718e47151a33b467b8d0b0fd21af43bf8dd90c4e) (ReplayFast.packedGroup 6 0x180427a40c7818e03142bd4003818e000a2ccca95088e0d0c2db45918bfa13e214cca8f043e10d414c458f951e087c21a8290877b250409283bd13c10e161c28049995a2a2c6138a851822170422c8048895318443c084a8881f1da4207458d888210bc2e5458386f233bc0de457b8ed215ea2bfc5d9151915f6499895288bf121c32143338bd60cca07fc0ff08bd15ae062882c8387149c3c681c286a32a342d283508acf107c3cf801f04011406243843280931eec6628cc3150e309c0248500826b0f4409a4469807a151423440ab879602ac64d45639932107a1c2ccad0709157e30884a90a8b177c6ea453b83be1d9c0e2450d8a4e1e440e14503952a11344d845018f761d4420543c186720f0227aca89140615121e5c3cb115e1634449823c81b3036454544ef89de2a32278c79f195e1b9a277c54f116d06a612581a9141e13bc54586c70b6913be40081a9049609241268a0f09ca23b454444ed890e1092273c5d50b55139627d816c89c707cc33984f089b32a1c61385c108b1135e4578771041d135617d818b0cc1131e3cf8771083d0896223822486eb1ddc1ba44bd951a141451d805681af342c06b420f841e22bc2c688930dcd0e161d38cb70b1a02ac64d86e6806b00d4547418588161eec64d8577030a326201ac7cd147600d41c24275801610fc304837904e903d639280f484530e9c11444a99be2166224acdf10b4d11a66f885b088c737bc2d3400f8efe003a22ec77f1bb511463bd800e88931dec6ed423f847e33ea21fc23f19f9002e11f800a8807100c277441f880613d2205c40319f10f2e39f84e4876b1cfc303420f841e13921b2ca030815097e0578364842b005410a41ff84be07fa12ac3cb04a9041e0838a8e839b06bc0e64285850a2a4218fc31f1529015649880548643113427641bb8a2a06ea082c105150902360468320868b023c1a2409181220ed2094c6cd0251036e04d80da882f18041fa440b8c0219cc3e68a3b12b50d961b285f90d0102c60e980b084eb231413a4409942a133a1cbc809072d0e9e1078606872f12ec224438f868610221bccd030a9e191a1a3c7250a010cae4e3850685bb261417542bf941e186a0fac32b03e909ee1bc8aa114122152130c5910b1e212a0adca9101721a940ad421d843a2a3a12ac9fb079a228c1d3421d857e0872025c04b0a1909464a0861c849f0e3c54541079476041a109c5cf152908462f2884a8377140c39288e9040501de546850300ed03fe54284a501fd0656364878d0ced061610d8a8a82930c6c13d4089834202240a4416f84c2098c0a1416d926213520adc5eb00de11d20a3ca03073d04d612583c0822b175417641058e221202045ca89011e022c501849d082d036e05a873681b305bc0b640b1825610fa055ca8b195a15dc0c0409d93e21f0c231409990060b72044c99d150901fe548818b0e59016e2438420806700cc27a404d950a24343e6868f00fe1bdc0f94039952a0d1c20f400f8c4e18a42ef8dd8801b2a34613820f0cb6036c49d844f1366003464d8a890112304c25e840b195a00e4007804d1521003e01c800f0a42005402d81951521016e1e980398ffa309c107865b01b624ec50a89b319362a24006844f0112304c3c180ab187a2a1c3c880390afa15fc35c833b0fe500e6613820f0cb6113c0dc81c1035e069c548809d0ffa036c49d8a15150e326c544800d136602246098783187a30ec2e680ab0f221b3c01c805b152212fc05582e90baa03a4254837110b20cec3f182050dea293c12a405b951e02c42ea858307c616ac35c809901c2016c27140b18ffa285425f80ab0ca61e441b887f30676137430a86f50d520b9409d84d912e602c202dc9fb00b5022654387910d9e15043b4813503a62a440d381c114ba297c25f80f9142a1ff43a781050a1628543b48505121a084406c84470111041654782e90baa03a41098469049e216419d83790abe04140dd86f4813b309c107865b01b624ec2278c9b04a22a24613820f0cb6036c4d9893b1936113c5438a91028e0b8c2ea809d150e12fc5488147089e1e4436785410ed2084c12784690ace157c2b18135122e0b6c05c89c514ba297c26b887b151e28cc0c2409d98261e0c3298c3d187617340558a9105c61754544812307a6285425f87910ffa0dc42ff833b0c2a1aa40c1815b072e04541058a8f0132027434e85c8872f12fc54481230f2212a40e985170fba0f94155803b1036204434e89310b0d0946656840b097a1174609865308a2113c54385410f22003c0d784e7089e2a1c0d78541198a11443c88397001e145c128834b0f22285426384950ef1139e1a584a884a309441e94451897e2a1a1cbca870d9e1c9437785110d0e069c38e4255857e1cba080c7fd0fc2095408040898f2e188452784ed0112145c232438f943221ca1a5c5d5053508f639f840a81b316dc11e848710b21f1c06c85d70559024e3b485051476024a11ec5b7090e21ea007c00f002e148207ac72309ba03d20a3c25904b61482097c33b01eb0e5c1c7400d801a08f406d893b041e309a02cc7c9132e161a006c00d01b6196c1078c26801b11443fe814706720ebc1a5800d152201642f58a89025e250436789b301722a3c3e680f4828f194c543879114220d2c008800d12822a244f389fb0fde06e431084bf0ad6)) (q (ReplayFast.packedGroup 6 0xb545474109950e2a540cd8367092e000c00280a10b8a293c364878d0102088c203805b032a128c54289310ae20acc50786e509060f1c250840f0211059e29783171342024c54741098fba0aaa050c4970f1a065454886c9035a06bc2f58381141e0f7c036869b1096141c33985fd05ca25cc27c40038a060d9c0848a8f0d9228ec00187cd05b6028454381f902ce0b4415d8779036d04260018367152a15240d681af07a9000e548850309460d9c5428137021206840848367150a17641058381031617545078a870e3e1e343648a950852000c52781ca83432a3c04989ad141e0e042ea807b0f96095433e801a82132a141b38801049604241b3825904b61382084ca8f012614144868579020e04243da40fb8a420cb2050ca870f1a0d9c54a8a9100c623dc1fe86c9026e2a241e681dd0ffa028454a813707fa2a241e687fd1522077447b81ad035e0d2c2f5829b07820c54507800102fa12c40d0850706b6293c2db40a19186293c2228195141e0204111817d010a07041e387db034214c412c825b0fba00ec05080fb03ce07dc1fc82aa83971f043eb83708013002401640bb9b72373429980ba83832a441718a0f0d3506de501867b065e0d920cbcdc10a710016002802c82df28ec28486730989057e28287690126138a09fce1d027d05561ac83530b6d04fe2f380fd1c51048e70e86330c5e38a421c8e070abd03f623185450929036668b8d1901b21cec37e401980322a2410482cf130a0a9c32e80fd10be1a744fd86d881ff150425287fd13e61d9c48a84d501fe1b7c27b85f10555032e6e683110195047619e88510baa2572080c5d5056d03be6e18dd50f6d036e299891c81b3346406d8d16805b00b454a40cb8a661842063cdb90aba143c24a4079951e382421c88d0805b01e42c2802c80f300b40d38a0f126200b4367857100f22a3c1b387fd150e12d425d8b110f1a065405186370a0e19cc1a185fd0606293c1fb84f880f3283c4988079005a1d3c542407993e21ff43e68079150e2c440ca86370ce60fca062c8491dfe184a051c0530dc61e3436481950cea18d428b845280630fbc1a18042805b0d9c062802d0982031c5488a85006223545428a3b029a0c7c4a0847d08ea072c1dd83af0bae082c05180a10285031e54488d50299031606284b5150d0316543802d07fa1b240ca878d0b92270450787fd0a0d030e50788f480cb121c44685af02061682016c02d151e030c54487670c02022c226842b00c9030e016869f150900b60168a87097612d40ca878d0ce60e2a032c4ed1512280c300888d0b8a1f0c4a086d300c902960ca86c90f1a11c203cc0cb0ad5019654487671406180406284f9032e057a028c9410b89004e54487670c02040c0094043824604d2018c25b0cd900b61f48941080e27c43fe8a0f0fa50086760839906de0882009ca890c9227cc3008477004100164d48003800600243b484470ffa243406386c9000a004c0e081b9005a13342e4402d921a111c28283350852169c243858b10f6175c3e388dd03320ab2009c3e91186101c2198941090e1f144b28744800b2a440048447000614143b484c1002600140e081af03721e544d6802d058e197c061848704261f442c582c90bae05bc10540058012111c2d8800309820fa44618425070625041bf837d090e0c142b88093023e0014001843b01de2a1a002ca8701f212d425f81550ce607cc06c83ed000a14243e581b70cba27ec3e78703008601e432f402d8f2a11ac0168a89094e00c436a4047810614da001c6c9000615045434003808e2a3c0048931152227c4001834306cd000e02c80090b621da422f86c1000626842d54047951e002422383f680270144009400993522a542d8836d03ca1b243b487fd141e24340638a8709762c440ca811d0b620db454384bb121a031c0f281950b921b245078101152210b43fe83130b0a0a1c306872d11862704136844501021f0403286d1000a1f1c3798a8913f6002408f857903ba029417a8046823b18dc05a83e507d6145c08e846503d604fc2be40098b7e16042c4830f14be283400441e583ca2a521e2c47d0bd619b20f2c36706da24340638a0f0ffa069c2ef8a87162217d454483c503ca0fec31b45df8ed2069c4868a870d1e23542e4436d86da2a522ecc31304a6108a1b6c36d0a822a1a0b9c4c10c461a640b9436d86da16c454384bb096a0654339838b8d92283c4988571017a177c229436d8d9224c40d3836d150e12d42ec844d09da1da434f89f1071517e621884ee8bb30d9c54781a7085512260f987c10bb21222238c6af00b211c427644d7996e135a001c91505f6000c1c5430386060b94040438b80b20e2c27f86ae8bcb026c05786ae850f091c30641338fc2283c4c78133050d055649881548bbf014c37186750a2e2a1a2ecca4f09d914ae129852a8323283c0c845cf8fa2087c1c845cd90821252245c90910b620aa07fc91505f603fa124c2490ce10c1604985050ed22a24324848b09c501be547830500de163a254c3110951157e6e0855e81ef1eec07b840a81df12ec077459b8f7610c2062c0c9018a166a2d8c78d150d0db6544860106d910b652e842c8b4f111c19a85b689c728ec498860113e61bec39284e28abf11742af457d8fba02f22bdc1650af913d627a8a888427111c115821289eb) (q (ReplayFast.packedGroup 6 0x283c02d8a910ffa283c014852f00da012a02dc1b1009724c451d816d06ca04b403b825505a100a60018a8f00b6012c03480b9005210f2025ca8f044e012a028c63f1181012e0258e97141e016c4a08a8f0872382400182711a5a391c05c8801077633b41948c27047e32bc1bc84d7118a09d467b81a1016e06a42088631102a016c54780b90776283c400816d0c9604b4769894106522a441748e4713e611cc74b84391c122a1c437806d00a22a3c17480b90c021d3c12e853b00ea0a8c2ce806480eb109414e87be80a3014c708862d1092062c08e813d021a17ec765851f030e3ab4750880b1c4a387428e8a4d03f60a7c260805106f61b3c429404b8006016c1a089410672283c3fe8415195e14cc54784351b9a09c42a78d03001610e47048a871a5a0ba40258c2719da36e426b823f074a06f467b862b118a02dc0d4841100a618c4708862d00ea2a443fe8a8f13f2283c4a0833905d221bc0498ed3066a10743678ced151e309c54882fb086a08747568a0f0a9e340c21c84730d4e006c3df8291040a0a7c0398e1d047608243bb866b0106304c2b14075884a0a743df835480b72a3c001805b034e0e340d38a0f01722004272405b951e089c704800304e22a3c676823f06f2340c2a7800b1a5a231407181a10822283c54886f905f6016c5488a8f0df20c5418685d5017220042c68a870a9210a421a86cf035e293c14e87bf096221bc10c85070a4204c42938797163621a4013871700ea188c06e807d02ed016e74b805b13e61804498847300062a1c11986f90baa02e440086510c86189449884870d9e180427c84b112de25a414b42339d5a1be42ea80b91002309c54882fb1c8e34b41388ced047e0de44628a0f1b9a1b3c0d681af0e9e0f546dc8ed3065212c4299886f195e135c22781b900f614743a08a4d11ea172c38c885d10b62654032879d069d016e2e2839500b60a7416482330e950a5e3b98672850f029445b4271874e309a0c0c1810795096622382590b89097e20381e704b73b4c2fd41a9800634b405d80cb035202da12cc941066a105a028ca8f05f6000c2238395065a13b4028874b0fda08ce039829681d7186411986cf01d50956367853a84533b2c27542238f121e74550422189d6079a0d8c7fd0361079e08c81e683532a440d4832683f3147c23981f8842b24c4376807706c906e61888dc10246375440a88410c8204fc0dc42138e4612aa108c53308c50826723874f109203941858e130c8238940e6c11d101607320f1cecb1d8e04640f1813c840f212440582d9135e07e632081da839b26bc0e641818ee206020e0c11d0381079e086813c83cb083c3b8806e83c713ac08640c58c5e1d5c40a80c483b704740e6cecb0383070409e41b9823a21240dc813c83971f9c08641c18bf604320dcc749021906de750818683433734299862a832f38ec103419585ae19120c7c2d71d75062e3ea8644830f1f5475d41679c5639020afce290c65056e7148e408017002c30541418016182208eceff0c09046677f8442821b3bfc2004109831616aa032c43500c900160028a908207062408e40ff869a0f1207bc0b504bd005e00b821481af083c07b40cd8b4e2a52054c385150d01260248a86814b028420140a38952032a050c3cb0815024e507875a811708440c781f280f70aa42d5406f845222ba035c6f70d09014e6dc8196809701bc17f404182c21d32009c85f002500ee02f814907e100b627f823a8013340c2a780d6800b0bdc28d82af0661000e1b38003000a0d0c54a4007909a061c0f1400586ce000c54a8339000a0d344a08007092e00b40a68a8f0172056c00482e8805b0d9c54a8003150e00145428497005900264008a870baa065401d400780060d9c4a084a31522001c16d824b062e283c5428a8707be2a3c029809300f5001e1b38003152a125c1a68a89067200144a0808b0d3e2a1c0ca80a115221a7c1b38003150e06543c6834d00c6074c3648339128204dc2ea834b0a62248c48d83df07c60ba43fe81af00d6073418083ad151e07c451d87cd00120f64138885f140222ec025882f0082076c2eb80cd019e001c31c40a18ffa00ea045c36700062a5424b8005150a2a1c016403b867a12c401d8013035e28ec1ea8a8e80770cec00985a309da293c08c402d8f1a0eec2b88a0f068a0f7c0868370802719cc2c8833a801319cc35784f90ade2d040a584d30911000e548836701460b6c05186c9021218043b3800306ce04dc501800908be123c1f485990c9219f4081858b0b5e06e43fe833b01be004c01680730212000c251814109fa02a422582fb091a03fa009c08b00261ecc246803b09f900260848a0301462a540cd800306ce00240a68a8f01720ba4543880100da028449880a481ff1aec54740df894a0682051c0ff06ce028c1258a850d92042430087670c9227cc06f815f0a362a3a07fc36701462a5454289a90062283c00d8a870f1a059a051c10914062a1425286c906ce15fc051845f091e1b0419d87fd0341028e1b381090336125c54384a30dba2a3c54282bb03f224c407f8a0f0ffa028c298816083430dcc415410995220d9c54484a3152a2a1c3c6810905b600c45428a0f0036059a084c7fd06ce2a5424b8a9103362a1c3c681950d92001400180a10b8a293c0408223067a175408482e907c6) (ReplayFast.packedGroup 6 0x1d5c70882cd1c4a1904184851f1d9608840a88ea11c8e22c2056c0671c12045c6e685331a5a36e468183b5151a153c00583a50c56104454784391c3a18bc3fe8e971da6076c5458caf0436060406e843f0b061eec46280b70176014c3ab8e11059a3894184808907d2283c0c9406b8f9a28ec2fb85fd029207ca033c06b150e045c542890d008a21644f887fd0f9a2a3451d8505033625041fa86f70bae17dc0be84831516285417983bd07760ebc1ef806712c21342035ca85121a011442c87cd13e2017c3fe86ed10c62a34035843b0b3a08042ac80d480d72a1408b89f10f9a2a3451d8e1d015a24343fe86ed008a27c43e68a3b07d2064c4a08839107e01ac0e48a870a4e0c1a056c055111a04b408880ad03be0712056ca8d150e14cc6e68d2d1b720ed4542807719360f2c21f8141074a18ac2c188c5119600f448687fd0dda28ec4f887cd015a069431789310d5e11cc756804510b21b8c2828e970d1e16e428884d10406391c2cb881519da22143208cf71c0e02dc05d8053030d035609480d484032a1451d850510f506ce21a81c9036610920bec11f0879007e61e8c3b003e174c10040d58f9a28ec542890d0a0a27c406a817d12a21bdc2fb8323118e22cc431849b063508264cc83f2840f0efc45b4117822e2a4206aca850942035408242058a820e320fdca89150a02740e541d986ea2a2208bc1d90626045a0e0ca8507922a3454486010396275c543809d02aa108424382a30382015a0b6c2530a5a24540aa8319084210bc0b641f995122a143bb84fb09e907765468a8515121ddc27a8a8700fe02720edc93105e5076649887fd141e0a220e6c1f309fe0dda0e5c54b1511027654284a50cc202740e0c4f70a5106c62ee846c835310e4316419f887218c20c3c757109238440abc51f1c4a3b2c4058157044105fe4cc896282fb243449b893903d6231c14a417781f225da0b6c3cf0a5502a65428a870b82309c6088cf703ca02a20abcea102a105561dd837282a72124318830b0c8207320a8cead08e60b820a6c993132a088c2f9414383d611fc19241399822309c06e84c6811704cc0d5847f011504c62dd84b50771045e129842281ff0bdc17640eb847e0502070c7d100e622941494071995a2a2c5448c9b047a01c203acc11150a2a1c613807481bb304426c8a8481b70bac2f0880c81573a840c78063023a04f423981ca81133ab40fc40859b72373429981b91d82266c76140718f3e1d44038408181de384203eca8703e6144c411839a80ef1f34501811680e3304454280710f3d01d62e0828c80e304e420f8567016613a2036cea3031d01a62398eca80572a1c5458a15005615d2032cdcd01b5018e239818a80b716e416040419522092c28d403b9516188450c84bf0f2e0e22014c3b50155007648f804080332a543fe802915121a7c00182710052326c5448c27041e10fc0a08d2d00c636e41d28379118a11442a78d030032250400e81d3023e086c5438a911c8e0544292858510d233b436781af001a373402983110a66084401e806502f605fc0ab8153130a32bc07f86e71da61e7c04185351c2618b4424803b00522a24001811f03a6006429281af067e00bc034403b9d2e0fd451d89f10f9a17dc2fe874501c2016c2998db91c4a0b9c70e803b1825016e4058ea1031e016c756847912da19dc00983c680d30d5c1a9814280cb21a433b806505aa17241f184b080cb2a2434e802f067d018e00180291512047c0cf40198ffa006400180291512047c2c28524803300a45448003023e149436781d3150e0f6c4348063003a2a4400c8a3b13e2283c33b89310bca0b541f1808480b718c440588151d42193475a8ecd0381006654880291512000c08f8525001a018c6dc8d2d04e2326c613820f087e074c1ed8379118a373446580530422370467686cf056207c454388690d7e14cc13a8451007a007410d88f70032077402d86311da6283c03284190f9a05544f8835f0112050c0be87f5061a0422032c6771c8e2a442998dcd0b6e03345278ead0102019434d80690b56381c17a839d00e9018e00180291512047c0cf401d951e007440080b88097147c013ced303b500760258a8f0872382400182710052326c5448c27041e10fc08f821b150e34b45488e47033e089c05c869f02a2149417d8db91b9a007437c8ced04ea0de429386cf035e003420d823900e2370429980691da601b44628677001e032c188802708d2283c21b80850c62141c03a806307d63ab4209897f044a1e6c32e83ec80972a3c113804a80eb37544208e110c5a01d4103404b800600a454481d307b62a3c08f8a87072a21a403486cf0cee12c403b800300522a240e983db151e0e54543811f10d201a4258804a80ef2a3c21485b7090e1b9203ac54f1a06177471285351c3a020c14784f080d31754174406589620cac31b404b8d9e293c50785068053000c01489f9034e0e3412884fb012500a6025814d0051018e28e8a4d01d5012e0258063000600a454883d305de20041ca807f03be0852031c1ad035e0832025c00300960ce409b8a0f00522a1c16d81b10ffa1afc47b805b04b227041ca853b0386141c36680630b2e1f740ba83c70c320cec03b406393f214a4410849d03b1016e5488063067204dc0d681af0bd60a6c105831506020f0a025c0290ffa)))) (q (q (ReplayFast.packedGroup 6 0xa94154891505e20edc070840d073a05cc64d826f00ea373470982e7030d01c65428a8d0069019e36d8a8a80bb012419a83e880932a1450785b5024a2a3401089f1126201645488049141e16d454689f1126201645428a870ffa14042f284830a3a017408b82bd017e13fc39283490406167445a873c80bb2a3454282bd0aa60422024c1251262283c4f88a87123e1ff44b38a4d0a3a25c408b848309fe05143928203116a02642028112808f197c3124021950a2a1c2e08c271c3a1ff42998ed31a5a2a346dc8c11076a391c0108ead141e01745458029009210fc24c81410b7a231422880470a0611341288e9710d610544f884730bca326c02c8067151a008454880470a0609444f8805900ba2a2c50787fd082a326c22680250c9e049443585e508e6109474b8db918220ed4014843f0282012424c85bd1a5a23142288a87097e3ab47238a850b82309c2998ed309a2143408487c319da025c1c880a50fca22dc6e0845d08d206e46e6831300fe1834396883d04da09fc291406780ce10e467680a5010a309c6088a85150e17040528d2d076a00a421f8049093223145468d2d1b72153c3938177116e01c2042c0c5082200f47048449121a1bb445c8dc080cf2a1c54284830012019c54640719c12157a023cdb9076a0174014843f0282012424c85bd1a5a23142288a87151612fc542850b141e0024546824f0e4e18844e8804711860c841f085170fba132a02ec11f115234b46dc8c11076a309c5428a870b82079421f8141074a047c0108a91151a0de44628451008e01c45488021023e34b45468c11076a309c5428a870b82079421f8379118a36e40a083a508a2011c542853d0a7e119454682bd1382283c267817f021213fc08780e70fba017405e407193822a1c542893102fe070c07c810880cf2a145478505121a01140bb8977020e0b040f089010b4901764a3894b0fd5011e0108a0f1c8e3b4c5468e971262133c507801b08e6153c6818ead150a2a1c2e08c270a6634b46dc8c1119da02a405b8dc108ba11a409181b9102a3734044807f1092027409f8c9b083e011a010ca911c8e2a1454385c1184e38743fe8d2d151a36e460883b50866111c1f48487118625044f881c90a4e017454883e90392149c22388c313e225042198487150a2a1c2e08c270a6634b45468db918220ed408f81cf03ca0e540f481f1087e075413a837919da23140548451016e370422e84690042024c2f2810901ea03e202eca8b0052012450a84150812193c21f8499193604940a085bd118a0af42288ced014a01741be80590bca120c084809709fe1f9416088b701ea13446e087c30fba1174234806708720704141805301fa0672033c3e906fa10cc2438a8f00ce232448281010f3501761f489411516102409281c503aa33b46dc83b5005210fc0a084990b7a34b4462845100ba07242998a8d150a01c40f6820703b501c66dc83b5005210fc0a084990b7a34b4462845115220fa44a08a8b142a1ff420a8447118610cc7238e1d0a662a345428d03016e153c0388dc101061174234855d018e00840428315087216ac145819c83b736e46e0802108ba11a2084ca0f13e21ff41d5869b021103d654380f50a22039c3e1858704e625bc38a402195220fa422388c31d2e10cc7238ed31b72021421781c11b9a00840dc41c195220c4c396823104fd0216548844711863a5c7238ed300ce0212035c9f1147601aa070ca85106e0384330419d8eae212474b862f102a22c4750818f00c622ac12f419385f207540f741878352054a0aac5f90aee0efc64d828680cf27c4033406b921a1f3443186eb07ea1d141c8849b033a01aa033c067151e00d4282890d0f9a28ec083831304620fa4223860d0572250440089050dee1ed20a4cc11150a38447098e0901ca01dc0418c9b083d051604b80b300f904c654288590676120c2a94129894204c208bca87025e2c2c1cf84b508ad044654480910485043e0e1867681eb0af41a4405595160ed4657818119da33da004ca8d0012000c545805481ab33b40de40ad99da10c202ac65300a900260568a8d1512002406a83c9151e06d454340d5815a2a2400487fd13f203540568a89151a06d454340d5951e23644a088ac815b2a145468009001604ac1e6805f93e20ce43fe806707922a3c4988a0f0a0a243451d87cd00ee218c376805f094e10842e2835f149e03d40a286e903be156c256859d129615f2033c33507d100260048a85151201dc54781c10015007670e8439021d002608b8009150e002c0958055151a27c449880590ffa2a14226819b09da05541dd85e504ce1a1421e83df090613fc54582bd12c20b0432784d0801327c408b87fd151a2a14004801d080e002a00ec0c31262283c3f0805913322654543851d011a0f9c1e38483003a137427f83510406167445a809880171ff415f4009950e019c0568407150a170408b805508e63ab47048dcd0a6634b46dc8d0318220ed4546854f00160e943158411151e10e470e862f1d2e309c06a863f19360f2c050843f0b0602dc0048dc100a6232c09f8e11059a389432083090a3e3b2c11081511d42391c45840d5984e2a142e084731d5a38246e685331b72340c60883b50a9e002c1d2862b08222a3c21c862f1d2e2a2c657821b03ca037421f85830f76231405b80bb00a6) (q (ReplayFast.packedGroup 6 0x6c410d83dd1d42063c03180690442015404b825701b501564f887fd06e604ba022c4ff0f4500b64f887fd00122a540d681af151a1b3c5428777152217ac06f84dd005a0cea00ec009151a1b3c542804515121ddc00e80550c7a084c27b8a8f0e6601aa02ac04515122a3402a81b5150d01ae057809b151212944fc856d141e24f41d4405580122a546dc807b1b9a34b454681a7076a33b411f8379118a232c0228c990796113c0298dc101fa14cc07583a50c5600f40358009152a011454481ad035e2a1454885eb150e0dcc02a406b9da6391c03c401d9b7201ec6e68d2d151a002454a81a7076a33b411f8379118a232c0228c990796113c0298dc1027e14cc07583a50c5600f40918a8515121ddc70e854f1a061b3c74b81d900ee0b346578a8f1c1208f421c8e111c4a007403582370b5e08d43cf84870316020c07285db032e3a840c78ecb0442079c0a885fb0b323b4a035ca85008a2a2403d80771b7237346968a8d00122a540d383b519da08fc1bc88c5119632641e5844f00a6370407e853301d60e94315803d1c8e01ac0228a91152a2a145448009035a06bc2f58a8706e60152035ced300f101160048a8d0d9e2a14022806b1da601ec6dc8dcd1a5a2a340048a95034e0ed4676823f06f2231446580a9016e370402980fd0a6603ac1d2862b007a391c03c406b951a002454286cf008a36e403d8dcd1a5a2a340048a95034e0ed4676823f06f2231446580a9016e3704029813f0a6603ac1d2862b007a048c5478e091c2200741858a871c3a153c68181ad035e11cc0488ead0c822a4472385eb116226bc765822102a23a8c03580e5010601bc03880851935024649889f108e636e403d8dcd1a5a2a340048a95034e30441da8ced047e0de446288cb015202dc6e08053027e14cc07583a50c5600f40918a8f1c12384400e830b0872283c5428a870b82309c70e854f1a0606b40d783430e66117c74b85e503162a4472385eb11620f7c750861f031e13fc0448ecb00ae2a2c65782211936086c11740459476243454387fd0d82218c4bb80450166156c288805b11f221743be855908aa24041114089950e1e5c288826b0701021e5448a8b043632bc5428a870b82309c64d8d2d182233b40fa4085951a2a143bb84a513f218fc07b83b300ab1ff44fc8a85094a2a34415885f00a901fe288805a80f72a440048a950e62183203cca8f00ea067c7048e11003a0c2c70e8e25087222c40558e970ca211cc756815280eb387421c875680e330445428a87184e170420f406f995e2a2c5428a870b8204e2035ce1d00f1019e0d881b6803f30445428155003e17e202fc0a11a150126024889b01e500260048a9480bb01bc3dd8d2d09de0b4c64c821b015901260248a8480b713fc2dc87348043188450c86a8801300840048a8d166e2a1c001824e809313fc02d402180922a345428021001227740e54049804201245468a8502560f3402f4049801200840338a87001200844ee8a850bd214cc4e689d313b627147238a91025634b4546821b039e012467680a900ba247c20380590fc201ac1c6816d04ce29342e1863500fa043c42185ed0b3901ae23987e11d5a36e460883b5184e2a1454385c103ca10fc0a083a5037a23142288a8d0012276c4e9806b1c12104448f8e97139a1bfc0b080bb0e8232bc06c819f01ba20542188641116e014c70881a91092147c765822102a23a840d880e5010607d409c8c9b1a061ddc52685c3040a04c2024cd2d1b7230441da8c27150a2a1c2e081e5087e05041d28e970a66008400489d313b6391c5468a8f1c0e012401a890d00ee0fd43768dcd1c3a326c2fe862b080e02840d284111d5a12643178473118a205432080bb0eae212428f8ecb04420544750880b1c4a3844029817d016d019e54389dd049d01766968db918220ed46138a85150e17040f2843f02820e940108ced037a231422880a91d2e391c5468e1d080e10e424b8ead1b9a11cc465803d0c5e2054320838d08e63ab470e8e97150a2a1c2e08c271b72340c05b854f1b82014c09f81491092055a024c497004300845448a8d150e06d45428a8f13f21ff4024805d086a2364461843312820b0c527812d0266115c25a8055122a01ea02eca87009200845448a8d150a27e43fe84a509161ddc0488009039607ec30089d1139604b402e8a890c021ddc219850105461fac27b811080bb1f8414083a30906244c543891f0ffa14740618117029a13fc392820309a222d439e4055950a12943bb865903990126723802115122a3454381b51c1234b46dc8c11076a32641e5843f02820e94542827d184e035c24c88c508a210445478ed31c3a07e421c80b70abe1d5c02487331d5a07740298e111c4a11cc0a9404980422a245468a87036a2a3c21c8e1d1a5a30441da8c99079610fc542827d184e035c24c88c51b7238240fc80b70abe1d5c0a083a508a210443178e4710920c2c7698e9703ba0224029819c804300845428067004201747568d2d1b7230441da8c27150a2a1c2e081e5087e05041d2811f039e086c0248a910a663b4c546854f0db62934657805501ba1264462845100e210d40c981b3084a21140e484571a0602dc0438967026633b425a879f1b82095c041845d0aba031c01e8a91086a086c7238a85150e170461387fd0a6636e4608807b0882) (ReplayFast.packedGroup 6 0x33b402d400f9522002400782470c19003e6088a8f1c0e00845458caf1c8e01846818009184e2a1454385c11b9a38740438d2d0a9e00a4544821b193608f435588b7009a389403783d701020ed421f807b02822314071800f019602440ad88490616047c282847314760654049813d021a025c4d7806d1d5a03342238ced06be230c0328037003a176c16e40819512086c64d8d2d19da016a037ce1d1c0e00845458a89043630446578029076a10fc64d823d00f6050469688c501c6153c0308d030d5622dc00780cb0122391c043804d1c4a056c424830b1b9a2a1454385c1184e3a5c239818b012604f4676810d00b602aa030ca9500422a2c54481e9023e0e4a02dce1d014e176c2a7807680430084543404f9186250c31d404d9b9a0202024c4b709921caa010c0211529001e3eb800680432a3c0248021009a0cdc31f8a11150a24c451d832913e61fb40b1804f02de134444b889500fd00860248797013e02cc05b80c50182030c25f80490f2e027c54780b701662a1406280c1018e1c8c3108a110a0a1aa409d8021110e16cc367870b017a230c2238174804301243cb809f016e02cc00480c501822a4401082470c1900863cb8a1101662a3c01080bf012a023c05481bf12360182026c337150a1ddc547850500122a44026805b150a1e5c004851704d614ba02dc0cf019211940f5817102d6237c46186cf035a06bc3ca854d0a5e183402d404d81760cdc3cb8621150a2a3c2828009080a033c064806f016a031c413859f0b0202a43fb890f009901be5428405066e2a3c04e81f3019201ba067ca9100122a1429f852f0baa0c4c05440c9845a2a12061c0090caa193c122846502d6237c461852f0b0a175405440c1951e2a1451d85fd1332119c2bd81eb048a12e423f869481671b344a7409f816e01241478a1100122a44064809f017614bc2ea83130c3d027e5488797142200245428467013e1344060852f02d60c4c130826a813f2a3c25f8a85121a2a3c51d893115221e5c3108a11150a141437780b3048a05c40b2816b095e109c061809f11fe066431a860310a1030e0048a85134214ba059ca3b12622a243cb862114222a1428280b308de1aa40f9816f0306047c18e89fb0926030c0a540c9950a00243cb851704d614ba063c6b90642230a030ca8900120f5c39187970c422a14282846f0d52185c0c1811f02761ac43518493095a129c3be845b00c2290c38a40c595220024542853f08ca14bc2ea83130152193c2f782408187129c15a40218f2e12fc010813b150a142c232824103d502fe542850b032102f6387847f0aca07aa05bca85080a002454880b70a7e14bc2ea83130152193c0a740b7951e02da05dc7970cee229c36789c0816f12fc542840508ce11fc23082450d2a07aa026c04d152102ce54285bb0966041406786a880973a5c239804a80932a3c0da8048809b091c2a14049834e113454480af0a0610942438251097e2a145478049150a2a3c486871e809310244f887450b92195c02c804d00921df43ba8986815f069c0048a850a7a14fc548852f0baa0c4c05640a9815207aa056c4bf142202840e481e906d102ae0db8096815311fc4b040a18a4e1e440e4409d950a1ddc1d0409b8a66173203cc53300f1016e3cb85d502f22682022ca8d09fe0114367805a80971904025401583fe07d46e182768023004400a84da80530ed40c0802881333b2c08c40979d96096a049ced302390246208815e807b00f431740858142126203dc7bb093101e64208e1280ef09e4032406f88ca050a022c045151901ae07f8a9080d3131c01940178022005a031cdcd18220ed46138a85150e170402a843f195e11640c284991a5a231418880cb0422382407784bd010d017607181a080b714043f5401f99da326c1e58cf71512007c5464057825604d2027c777009d01560f2802880a72a440048a851002201c01580fe809f1ab424f8572805b2a2c657805c803b1b3c0bd82690215002e681854f123900260048a8d00062a2c329824f150d002603d8a8d00122a540d387fd0016026c00e86cf149a283c1958a86801b18645268999141e24c42d4400b805a2a3400e8a85006a00344f887fd009e002c5468a8500121b3c54a81a7008a1df43ba801d0a2a00340d681af150e1b6c02d8a8b152223bc19980c30cee1e741ff400b80f62a340048a95034e007454286cf008a1df43ba85150ffa2a1c48f805b11de23cc3f0800b0cee078413d404f86760e444a48733018500b60068a95003a2a145468035086a27c43fe80090d9e2a2425287770c022a4402285ad06760eac0a380d30b9e0e4417e894d0aaa015a006c01d00122a343678a850ffa27c40068a3b13221b441a48561037500364f8807b0ffa00745428a8d00121b3c0068a89094a1ddc30080450b5a0cec0a380c9141e0622006c00d1da601ec2998dcd1a5a36e41da8009152a33b407583a50c562a340d3823f06f22314465803d003a2a1401a8e090176067c74b854f1a061b6c054806f016e020c02980e51c2206a41668e47109206c4055400d9522007403d8a95150a2a3401a8009035e06b42f58d2d034e30441da8ced047e0de44628e09017600b400680531c2206a472388490a6637346dc80eb074a18ac465803d033e3a5c1668c9b0a9e340c5438c270db617040278a8b195e))) (q (ReplayFast.packedGroup 6 0x21dc54680050012023418d8465000606ac0188a8880172a44004800504962a14547800f150a00045478a8d150e247c002800700120f441c7800a801f12f4544400b868e101400940078042001c0078a88800f2a340008a8715160a3c5478a95034e28ec002812b150a12fc48f8a190fc2213437f88010a0a19942038739057a02844d680d1000e0b2c03e4001952a000424b8004800300240028001062e0042001ca85072e2082000c00500120c5c0008a8d0006002a000ca87000200144ee824e8003000400a8003151900560008a8d15162a143b489a90d92194c3b088d2800300140048317000200465478a87036a2a32000c005092e002400283170002002e5468009000a2a441258a89126211cc7038a8f18220ed46138a85150e170402a843f0282326c0428d2d118a01746e6827d001600c4756821b026e391c70e85051476004419c843d1d2e33b427789ad1a0601c4065854f0106024402688151c4a19040b388490a3e026409e810d04523b1c0eb805b101632bc24880890f9a0f640d18026802300140048a8907a22a441258c11184e2a1454385c100aa326c13e800b00623ab469680430336008c681854f116e004410b836106ba108409085208023387460883b5184e2a1454385c100aa10fc0a08c9b010a34b4462805d0196024451d8505000a11cc6e681371c8e3a5c40a8641002232bc043804d1c4a059c00e8849036e075c0f14011800a002454483d11522092c0ae849304c60ec2007c03b150d0006543803b000a125c5458009150e2a44002824b150a000417b806b022a014c0084001951e003c5468a3b150a14144988009150e2a2c25f80051522092c5448a110686101c2cc819b00ae1b3c00087af0c4202243cb87d106ba27244ef816f0a12161c4b68048801f3ab45468a3b150a14147038009150e2a2c25f8c11076a309c2e08055087e050464d80851a5a231402e8dcd000a2a441258a89142204ac1e88473195a03747238e1d19da007c0518091001e340c2a7862101121e5c00d80330aae183c0e886b500ee013424985dd0bb6059c02d82df135e0c2c3268099027a04341148ec703ae3a5c19c82650a8d00464b0802a801f2a145468a8f0a0a2a1c54584bf001200141258a110256069c01a83df057a02844d6811b000e1212006ca8b0ca6093a002ca8d000a000c5458653049e2a1a005c21b19da166a002ca95001e00243fd800f0012001410f8a9105ee00a45428a8700162184008800d002607dc20284f30aa20cfc43c812705420a62009c7e1141e02345268465011500460048a85068e01fc1628298801b10d400483f709be0e1c00840058012003c3fd80051522003c543800b00120bdc5428a0f10c200343fe861f0a3213fc40c8660800b003c00487fb13e224c402c8a8900122a4400782f70052002c543851d150a02340fe8a0f000a1ff42da8519024a204c40e88190b0e2664339848309fe12041bb853d0b2a0dac15e4005950e002425a800480172a5454280091522003c3fd8a8700260e5c0da87fd141e0bdc014800b0b1e01cc3308819078e1f8c3ee8011104214840fb84f280172a1c00981b51c122a14004800f0ff627e43bb87fd0a6630441da8c270b82015421f8141141e373421c8e1d1c8e153c6968e9708e624c430080510b6a016465780d5118a01740b488150016391c74b8a87002606d4704800f0872387460883b5184e2a142e08055087e050400487fb141e1ff44fc860101aa34b4462805d02d220540288caf01ba24c402c85b500761ddc10d8663005a168c09480cb03e601d44248045002d002e64c800b034e13ea005cd0300be22dc06580751092012c0c58ead0126011409e8ced02b204340058015012e01e403340179d5a012a009ca95001e10e470e800915221fec2998c11076a309c5428a870b82015421f81411936021469688c500ba37342a78a8905ee00a400980651a06017c45b8311007a01b47568e4708e6013c5458caf010e086c3b58ced00c601dc03a8079002d009e3fe8a0f150a187c19d89231236257c390401790923894185880b0c8226bc013401395120024548800f0ff6283c2da812508e63a5c17b802918220ed46138a85150e170402a843f0282326c0428d2d118a01742998dcd08723874723854f19da029445b8311007a205401c8e471d2e003c21c8e1d00122a443fd853318220ed46138a85150e170402a843f0282326c0428d2d118a01746e6854f014a22dc188803d102a0bdc014827d1512142c2338061002e2a1c3cb80090ff612fc49889f100b21ff45078a85034e113401b886b0dde179400984550826040a00bcd0300d2020c3b5809b00ea21240258ead008e197c00b4039951632bc043806304361dac03a88490096062c7568093027a043404b81b71016389403c800b034e00e40c6404f926200240078a9100da1fec50782f70c42119c03781f7035e018423f804f0caa279a037c4f30aa20cfc29088df0fc60922036c22b01f5005e00b852080cb2a1c54880090ff60bdc54281a7050a20040e485ab03d217540158961151501860fb84e7015100de54880090ff62a1417b820b08f62a1c1b185d50a7a14fc0564035815e2a1a014ca91049a0ec2010c0091522091c306400f801e2a1401a400f801e2a3c0da8a86801f003c54a401d9512086c64d8d2d1822) (q (ReplayFast.packedGroup 3 0xc5488019151600440098009151e1f3400780070cae27c43fe81d3038e001450a8a87001619dc19d400b8fe60f8c418400995221ff454a80191516004436381af000e195c0e981c7000a285417480b9150e175407484bf0ad21374004803f047200bc005833b0d72145c4be400b950e130c078851100fe002c1014013952a006454580110e9e1b1a008c019049e2a1a007ca9500322a2c50a8007034e02c4363844d0049002e2e385e2801305ac0768244800f0064544803b150d001636787550a49000e49882088003000400480410009000654a800500120004548824b0c1900065488007150e2a3c005800110f2) (ReplayFast.packedGroup 1 0x151a000400c8a8b000a000c5488a1107a6164a002ca95000616143fe800700322a2c36385d11181000e00c8003001a2a1a001c009151e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a00400a000008000000000000004000000008400000810000044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a00400a000008000000000000004000000008400000810000044000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a00400a000008000000000000004000000008400000810000044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 52, 59, 82, 87, 122, 183, 205, 207, 218, 229, 231, 235, 242] 0x408a00400a000008000000000000004000000008400000810000044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j7.mp hpred)
