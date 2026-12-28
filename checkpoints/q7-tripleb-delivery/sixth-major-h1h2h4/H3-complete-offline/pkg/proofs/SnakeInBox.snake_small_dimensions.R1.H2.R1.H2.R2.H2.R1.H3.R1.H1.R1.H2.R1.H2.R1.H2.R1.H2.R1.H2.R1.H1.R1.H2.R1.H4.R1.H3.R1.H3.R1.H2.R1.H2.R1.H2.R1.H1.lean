import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc357f2fc)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3646b897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdf5b736c)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd259d338)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x108a0f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xea5cd252)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346588d)) (.fork (leaf 0xea1b434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021e434839) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcad8e240)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f23646b899)) (.fork (leaf 0x1da1b43584d) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc578a7)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe45c1380)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433865) (leaf 0x133836))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd9dac248)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbbd702de)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf1ddc256)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a2334658c5)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2844e895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xee1cc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc758723e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c4f897)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16625449883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e234466891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x102139) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb6d66234)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1722644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee5d5254)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca19422825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2844f897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca31452865)) (.fork (leaf 0x20220438841) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xced96242)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xde1ac3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1da394668c5)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3545a875)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe75c7250)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x20238440861)) (.fork (leaf 0x1c629c51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2444788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdcdb224a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbfd782ee)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4e01c)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xf5de4258)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d236464889)) (.fork (leaf 0xe619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21dc39867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11f80e)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe05b9370)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1e2344668c9)) (.fork (leaf 0xee19c31847) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12a8a4)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23346284d)) (.fork (leaf 0xea1b432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13a2540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3a472865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x121892)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe65c5250)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16629451883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xdbdb024a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439855) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x1762744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf3de0258)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba334658c5)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x19222424809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x120810)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1da1b435865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1be36c4f89b)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf37c)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd7da8248)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b22e44c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b8a6)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd0d9a244)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb0d5a2b2)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x129822)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be3646b8c7)) (.fork (leaf 0xde1ac3182b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12681c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d432835) (leaf 0x13c848))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11e80c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf7de825a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b234464889)) (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc4581300)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3345688d)) (.fork (leaf 0x15a2a452825) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdfdb836e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1a433847) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x123816)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11a804)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ca38c52865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcbd9031e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b235c4c859)) (.fork (leaf 0x10616d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2ec568ab)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744c895) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1288a0)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b23544a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1942a845)) (.fork (leaf 0x14227448821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2744888d) (leaf 0x142854))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12589a)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f460881)) (.fork (leaf 0x1762744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12c828)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23346588d)) (.fork (leaf 0xe619c31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1322240c809)) (.fork (leaf 0x1422744681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc7d8830e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x14227c4e89b)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16626c49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19623c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x124818)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb7d68236)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1161fb)) (.fork (leaf 0x1722844c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x122814)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1de1bc35867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c668cb)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe7dc8250)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1b43582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xde1ac33863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdd5b324a)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d439835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x5b036)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12d8aa)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x12620c09803)) (.fork (leaf 0x1422744a88d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21dc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc658523e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b435865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2a4538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c234466891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844f89d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc39853) (leaf 0x139842))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b22644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xed5d3254)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea394628a5)) (.fork (leaf 0x2022043f861) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xcdd94242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc5b8b3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c691520))) (.fork (.fork (leaf 0x109159) (leaf 0xe6dc6250)) (leaf 0x3783f0600bd1742d04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x15629c51883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2b44680d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdc5b124a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc32855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d88a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf4de2258)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 15 5 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1d432863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239471865)) (.fork (leaf 0x1021e43b839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc9d8c240)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43582d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2d4568a5)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b235462895)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c48821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd8daa248)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb9d6c236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x13e2744d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf0dda256)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xd618c2582b) (leaf 0x110619268))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x108153) (leaf 0xdedb624c)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d432855) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc2d7e23c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf8dea25a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232462889)) (.fork (leaf 0xd619431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc3d802fe)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee35c63897)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e638c59873)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdfdb824c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1bc34867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xea1941a825)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd2d9e33a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c436851) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeadce252)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346588d)) (.fork (leaf 0xda1a432825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021e42c839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xcb58f240)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f23646b859)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1622bc568ab)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x128820)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21a433849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xba15426845)) (.fork (leaf 0x1422744c821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12581a)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf25dd256)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0x1c61ac33863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12222408809)) (.fork (leaf 0x1422744a81d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758730c)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee35c5b897)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625c49883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234466851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x105139) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15623c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11b806)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x110a1f)) (.fork (leaf 0x1b22644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xee5d53a8)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3346284d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4b81f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x20220430841) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xcf597242)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f637c6e8db)) (.fork (leaf 0xde1ac3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ea3946a8c5)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x115195) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe75c738c)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xda1ac32863)) (.fork (leaf 0x1c62cc51883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb2362)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc05792f0)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x5702e)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12d82a)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744d81d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11f88e)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0xba15422815) (leaf 0xe0dba24c)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xce18c23827) (leaf 0x107607262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd4da2246)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f636c6589b)) (.fork (leaf 0x1e61d439853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb5563234)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1422644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xecdd2254)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1d436865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1541a815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d2394628a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcd593242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3582f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2ec5b8b3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xe65c5388)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea35462855)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c629451883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x10c151) (leaf 0xdbdb035e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d80a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x85)) (.fork (leaf 0x1b62744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf45e1258)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da334658c5)) (.fork (leaf 0xe61ac31823) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e639471863)) (.fork (leaf 0x106a0b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120890)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43584d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f636c5d89b)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe3dc024e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2444688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd85a9248)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d893) (leaf 0x149862))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf05d9256)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1422741081d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14624c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd159b244)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63746d89b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb155b2b4)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1298a2)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac2582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x143856))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x12689c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21d42a835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11e88c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf85e925a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d234464889)) (.fork (leaf 0x1c61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc4d82302)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe05b924c)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1a433827) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x123896)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb4561234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ae27c4b817) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12a824)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca1a432825) (leaf 0x130830))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xba1540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x102a03) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x121812)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1722dc5a8b3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe5dc4250)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba35462895)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde19c27847)) (.fork (leaf 0x14e29451883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19a2744888d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdb5af24a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c460881)) (.fork (leaf 0x1b62744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12c8a8)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23346584d)) (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x15222414809)) (.fork (leaf 0x17a2844e81d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc8589310)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba36c4e89b)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4c821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x124898)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1b22844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12b826)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3746684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e26c4781f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x122894)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728e3)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3182b) (leaf 0x134838))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee1cc33863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e27c4780f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdd5b3364)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc157b2f4)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x6704e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x14620c11803)) (.fork (leaf 0x17a2844e895) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc6d8623e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x17e2dc4f897)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12781e)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234466851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6565234)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4d88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea39462865)) (.fork (leaf 0x20220438861) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xce595242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc35867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba354668c5)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc638a)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x16629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13e2444788b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdc5b1360)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc32835) (leaf 0x128649276))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbf57723a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x87)) (.fork (leaf 0x1b62744d81b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf55e3258)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 15 5 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca19431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43a839) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xca58d240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac2682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394568a5)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe45c124e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1b235462855)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd95ab248)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba56d236)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf15db256)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1a433863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd1d9c336)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb255d2b8)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe9dcc252)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c63897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc357f23c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf95eb25a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15fe3f689fa8afb27dc25883488a9327f428885488af70e5c53283988af31bb43788a088adf381c2308e088aaf39342828e4e8aab228450442d39cba0b4c72f45538e5e1cb415345518d862a8c360454f936626dc504454993fa074c2a4454d84b60ad22a5c7e9133a24d228ac51513f1152627784da8a4b0b4c292413f827e1a2c4fd4093812616bc4fc45478ad21bbc365423f910a08fc444454585761c7c33d86748a87054c226454193e20a0404180ea8a7f1c0438385128a7b0a040ec82708a73073413a4537938a266c4af89da8a671e843d38a088a6326244fe452f93e2023c296c28101d5149e20685238a221352290c8ff120a2822289c8910a25147e47288df141114761bb83790535145626e88710a27225415a44b593e61b8c20684b5091113e62d789f101de043e086810f056113c64d889a309b513a64fa822f148e08aa26ec9f910da093443844d186e20db414d44cf93e20f6c04280e6898f0dd41b9829a89870d3c1aa82b0898339f4746437d86fa3362252c37d19ad128e1be8cd488fb0df4669447986fa334217dc2fb17e111d617d8bee88e70bec5f6447185f62faa233c2fb17d10c961928be288c70c945f04445864a2f7a221c32517b910f61928bda86d30da45e2443986d22f0a218c369178110a61b48bbe88170da45de440986d62d7a1fac36b16b90fce1b58b5a87e30dac5ac43e582e22cf2194c32916590f4e1948b2a86630cc458f437b86622c7217fcb0f06f60bfc58043c186f62bf21cac9ef0d290e3e4f585b0828327a40a0438d861212221c2c6eb0d021b221c0c6590cb6282204bc09705350dfe15c85a30b2d0df666682bf199d0da65dc82bb17750c965eb8bd902af055c4fa4323978e29045e4430197e62fd417ec1870d6a27ca17dcbe5058a2f9a079c0f3171d0bd617a8b9f171e0be417a831906d62e7c17b8b4f16be2dc417a8ba1170e2dea17ccb6314722d9217bcb8f168a28bc5a342f586fa05e60bc836b16c20c645a9836916860ca459982fb05f20bf4180832305ee0bd47458e8915850bd617a8ad085ef0bdc56f432386462ba2180c30115ed0bf617e8b0685f30be458b42fb864a2c920bcc36b063205c4194833116ea2ddc5b28b5f169e2d445a38b3f165a2c7c1bf82ff05f62bfc5808afb15de05e4576437f961e18d4585437d97162dea1bdc37b15d60adc576437b85f62bba1b5cb5505862d5a18cc17106d22d020b8c36b06f60c6417f82fb16222c4c5858aff16022bec577817115d90dee1988b2086d70ca4597436986d20cc41928b2286d30ca4598433196320b0458d4329964e0ae4594432585f20c6458a42f985fa0be458242fd86020bf457a430186460c04573432386460c947448e8715810c9617a8ace86470bdc56e431985f20bfc58142f985fa0be457942fd86020bf4572430186020c647438e85157d0c6617a8acc86030bdc56d42ff85f20bec57842f985fa0be457142fd85fa0bfc7428e8315790bfe17a8aca85fb0bdc56c42fb85f22b8417d82fd1d0239fc55c42fd85ea2b1a17dc2f715a90be617c82fb1d063a0455d42fb85ea2b2217ccad705ef27b456942f593d22b12179c00914fe002a178c00914fa002a169c00914f6002a166c00914f2002a165c00914e2002a164c00914c2002a163c0051432001a162c005142e001a161c005142a001a160c0051426001a15fc0011422000a15dc001141e000a15cc001141a000a15bc0011416000a15ac9ef13d62812158c9ed13d2280a153c9eb13de280214dc9e913da27fa14cc9dd00150a5e4eb800a85272704005425b9012001a129c807000d09464028006849f200c003424d9002001a121c7ff000d09063fe8006847f1fec00342238ff2001a110c7f7000d087e352800684371a7c00342198ce6000a10ac6710005084e3378002841b19a400141f98cce000a0f9c5d9000d07c62eb800683df174c00341dd8b9e001a0e5c5cb000d07262e48006838f165400141c58b22000a0e1c58f000506ae2c48006834f161c00341a38b0a001a0d0c583000d067e2c08006832b15fc00341938afa001a0c8c57b000d063e2bc800682f3153c00141718a9a000a0b7c0070a9600120b6c0070a9200120b5c0070a8e00120b4c0070a8a00120b3c0070a8600120b2c0070a8200120b1c0030a7e00020b0c0030a7a00020afc0030a7200020adc0030a6e00020acc0090a66002a0aac0090a5e002a0a4c0090a5a002a0a2c5230011050e290800882670fd4004413187e20022095c3010009049e17f8004824b0bec002412385f20012085c2f70009040e17a800481fb0bcc00240fb85e2001207bc2cd0001038e165800081c30b2400040df858e000206dc2c500010316161800081770afc00440b585720022059c16d000902c60b58004815f05a400240ad82ce0012055c165000902a60b18004814f0584002409782560002040c127000101ee05a800480d302cc002406781620012029c0af0009013e0568004809702ac002404981520012023c0a70009010603d8000807f01a4002402f80ce0012016c02f0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1f163e287c90d4a33da3e4c6d71a091f1636a8d128f871f0c3e286a519e91f1636b8d028f871b5468847c18f821f0c3528cf28f871b5c68047c18daa343a3dfc7bf0f821a9467847c18dae33fa3dfc6d51a190df61be87bf0e4e32f23dfc6d91995129625287bf0e4e32ea3dfc6d91991128e25187bf0e4e32e23dfc6d9198d11f623e87bf0e4e32da3dfc6d9198911c622184730dbe11165e7844488870c045fd44298f7e11c4221842917991efe1808bf88d4f0fc434f86a70f730f4c1bd83c10db51ede71684bb1c5d029e05389f4812f120c244818d012d1c260bd87088e830f243a047b38572020c03e40b9857202e404e807c8ce308cc09c86710cdd1ec606a81e1053e062c13b479d857617223cdc2b90cd504be15d817f029e04ba157c2a3055d1e5e14085388a4f149c4fe4751849e094c3a885828f1f235454c88da8a5309b4527827087970f2c178849b0a5102de16180b68dc71b8c4f947878dd227ca26dc4db13f9135626a89fc85930b243e54393872627e23c2c2bf0fa91e0e49b89fa8f030bc429440eb81d627c23bec87313f11dee43789f8813f171c4f6809e859f0afc167477590e227e22c6c2c10b191dce1658914886710cc4fd476d857604ba1c8c39113f10e5e1cb89f887370e6c4fc43f785960fda1ccc39913f11ab616286ac8ed70ae403e40e581ca27c2077c0ef13e1039e07389f081d303a44f840ed81da27c23b4c2b7006110ee21d89fa886f10dc4fd4435886a27ea262c2cd09890e560ab83948ceb0aec33a4767845227d2113c22713e908b611689f4868b0d144fb4765927227ea3b1c93b13f51d8649e89fa869b0d344fb4343868627da3afc98513f91d7649989fa8eb7263c4fe4759931627f23abc98713f9135e26b89fc8eab0ae42cb475385e614aa3a8cab5107d1b964fd89590d1e18d236fc4310dca2eb45d78ba517462dec4f88115171e2e4c5bf86df0e8f2d8c2fe8b648dcb1b945c7874713e22dec5bf86df01832d8c0608b648e9f073414f82768bb3363c2ec8d908e9b0c5418d829a8e97234c55a88d68de7309c3798c288a97152c4fd4405880a0a6a36dc6db16191b963728b9689eb13d4729474989ea39423a3c6e517311a9e3538b388d3f1a7c5a4474593f21fa447b886c8d3b035c0eb869c8e8707fc52182028e8327e41e8873f8fd221d21abcd3f06ae350234ec2b906e21a7239bcd8f112e3642398c145062e2352395c9f30f7615cc3744729858e0ac2393ccb3054632c2392cc8718d6318a391c9f101ce28c407244bb897627da38bc51d09bd1c562598487890e29a423f47139126223c50445238a4627f2388c9fb05be117421b470f93e203bc50e80ea8e17158c41d42a3854627d2384c28504d91c1e0f681eb05351bf60bd826c8dc3067c0d588388d7f0e9444b89f88d6b15dc2acc34913ed0d9e15b855885eb34fc1b38d4081bb1bf438082fb064a0cc45ea83690d7e1ad417a817106320dac5da8ba3176e2d8c5bd80f316c62e8c59a80dd13e103ce59e8b5101e62d945d2862d168d03ce5af8b4d16ba2dcc5c380f317351ad635a8b6d0dc11afe5bd86bf170e2e7417a8bb68e030c045ff46fd9822303c37e83238646300237ec3310def2f4423184750deb0c045fe433188721bd43728b9d06621afc5c446f597661b94373cb97171e2ec45d28a3d17451b9619886e197062dea36fc32916d10cc619486b516dd0ca61f986dd0dbe0bfe19483310db60bfa36fc6a716751b7634f8b4a8db727dc36d8b0b0aee2c2236dc9f31616016c58446d9997e0b2466046d799f20b1c67d46d59a0e051468446d39b8a24246e145578aae27ec712895b1c45155e71184991c4913d627a8e4f0d1e393227ac9fb0aae393c27a8e4c8aaf155c4fe46d19cda0bc473746cf9cea0bcc73b46bf8d6a10265b984090d3e0c645a746b587ea1aac35383e48d571a7c5a646a7966a27c40488b368d4b27dc67682ef19d51a8e11289f48d3f2d142e38b468d3b021c03e469b8fce21d234cc9fb0482088449944659c0e1194704422b93ea0534115422f845e27d21c6c4b107191a5634789fa8d2713644fe46918bf21eec31d468f934213d44fe468b839e074414d4673891e126c503467194560802337c2330272080a336c4fb046e07fa335c1d100f919a64fd8497080610ca333c45d08be0ac220dc0c3018e0a6a20cc41b08320a6a332c84b10aa0ad218ec9f90fd2238c4ce865a828b0c744fb4143858e05140a183028cc727e44388ab310e5072e31f81cb0c75196e43689f88c6b24d44fd422b846608b2053c2250456029c314c2350561186604780e68b3b27e415a859d0a2621ca30bc8d91536236a30ac1fd144a0802306c48714da1202302c70b0e0e28222eec80d054d155e7268e4f0aae26944fc45d9914a227c15a45d7985a310a2eacc77047231e22e9c88d1522221a2e8c40d0b9f12c423f45cd90ea27e22e5c6eb0d5e19dc36345c98cfa19d22e2c03313e1170e23f8a730905160625885808b7f07240ee86408b7b38dc1668e388b73296c13645b7856a1f8c43a45b187f627ea2d7cd611aed16566e782cb1ba1162672c85888b27103426a459194de136a2c7c40109ad0b4e1698e628b130b4c730457b8af627e22c3c3fb0a9116162bf86408b07093c12988388aff2a1c32142e585ca15fa2c0c3f908fd) (ReplayFast.packedGroup 6 0x29fe1ab8d3314fb345468e4a719a92352c1ab8d15120920ae4fd899d0fc218d206ec9e3105629f46098a7b14e2037253ec6df01b929ee0de8c0094f3376c2098ddc93c72f1c09f8bc888b7116c4f189f893c327844f84a7188e20cc24bdc97b13f129be0bd8a698962122a499c5f70aea24ca1c3c4b108990e0e1c3838301cd299611182511115171602685c50ed1298e4a7894d056929861ea83dd140d297e47783c90f1d29665d281151745293e1e483bc8d0f27ec3438a4b8fbe18d2524c5f30bee0a9a4ebc9d713f1290601d87688327064c0d3863c92b719040c8863a84a727ec15a892b0fca094c421449992b6126251ec9590d12154224cc49913f528e616d8a30848720f4121883a94630bb41674a2f89c2137a329c6550ca62822513c35d0561287628884de9437027403e4a198dd61a041c28a850d9501fe04c807e942f141c3d98083041207fa50ac48d140d26f614e89bc94271bac15a4a119bfa382a0e0cc27038230a2507c6f3182a22c2194cb7b0651283621384548d4f15b407345bd8b7a15b43534a0b9a3a34ca502cc270e0a30a2501ce07129e382201fc0eb007e039a0decc27037a30a2228c45114ce1152444c8950b762222500cded1bf91bfe61386ff185127fe27784de93df17340f7865a93d707840f1829a93d307540eb829a93cf026c05b46f9984e1be461449e59bf215bc4368dff1c1e26aa4f1ccdb05ca33724f0cdb7064236e222dccdb0fd6337222cc45b08b1277e3f4893e93bb19dc33a49d78fc6210c12885cc8127024c07349d3974a2e8c08dc11b02420ac24e1c675054d27066c38d9c80ff01fc3b549bf862e24ea4dec18504d526ee25884889373067c0c7863c83431b0c0d086c8936b2a7436249b18dde1b124d6cdff1c1d1afe35f82b0935721d43fe82d31002201c2c4880888b311645034341868213124d2c6af0d660a9a4d0cc5518d5266e41e8aaf107d264e2598946931f16a443b498d8ac60a9a4c5c635043e1d822aec55d06cd26263228a910c7d261641d81a3108516de4fc85150a2616a42db497b8a260ad43f1877c92f305ec4b7c4970c1925ae27984d692c727e43f489af0cb5257e2e08754928f061423f493b830a12e423f469584fa0a5413845078a0e1a5249cc9f90b5224b249bc2a705920d9a49ac7930d771ac43c642c98d7a1aec15341f3853a09da0f8c1f103e60b22499c56306cd24c615185c70c7524be4fc85a3135e24b64fc87e9123924ae4fd87610ec61f9434382b4849f1d8c127863492531f7c3c249278502032c0e68276924b104c1fc840d13f614164cf875689931324282492389e614162828756880b100c202461993e20a2c30c492183d2079c14d4837811e0e4a3cdc833106e18d2347c0830f351416347850513f50f7e2f8875486430f7c47b89f8863f0c7c190829a923f245c48c82a6923b27e4471865a8f4f12541fc838c8a6f23ac17887a70a6d244e4f880ef144e03a2487cd6b1b0924366b58d7e921735146ac49098f7e34ba482cd191a5d1b6668c8d348dab1b6436a48ff98fa3242479cc7d192d22864508c669193314463348c798a231b243fc87f18851a5e34b8c1e918b301460f48b58d2e3062458cc0518311fe63fc88af8f8a351a3fcc7bf0f871f0c69847bf8d4a1fe423cc7bf08f2338a352c6a51a351fe6457847d88fa1fe465448af91561fde3fb8c92915722a43fac7f518fd22a645087f38fe631a2450c8a10fdb1fb462948a190fe1f663ec8c4490ff1b44233c467185d1b4634b843d887a306a34bc87906030c04603407d8572030c04281e300f916ce48985b287df274c34b43ad87de0eb2052c3ef01490ca61948429972610a43688baa90f30ca4367c40b0d9e2e523ffc7ff09e9200e2ab880290eb1ffc40148739c0a3852438ce031c2921be7028e1290db380c70948699bca37da432cde51be9218e6d987d090bf362c6d1485b9b1a368242ccd8b1b41215e6b08d7890ab34ec6a848539a7a354a427c7c11a490df664e837c9097327c1be483198e63222417cc75191520b66258c5c81bb037461d482b81ba30e2194c81906522daa40ccb671701202673284c0900f399473543318662308a36fc3311841037619880dd184911c62388c088663201c37a847508c61b7c1988bd2900f11c4606480588e2302a260ce6909810b4e72d82d289eb392c27a48039c9213d23a4ce470e91200672287488aaf38842ab47ff9c3e155a3eace1d0fa91ff670d87d48fa738643e947d19b821f423e4cdbf0f911fee6de87fb0da637223fdc5951ba91f1669687c38d4a345a3e0cce90f891c9e67387c28daf33943e046d599c21efa352c4790daa1b5c66f86a519dd1b5e36b8cfc8dab1b54685437d995e0df2252ccad0949128e65584a28db3329c23e44798ff211e436c8ca50e4e32d236cc6d919851fe664787f798f61fd663287f3989e1fb662087d99856119e60b843d8602300a205cba908510c06368830108ce10f45e58ba708150c061808bf68da32e44367cb6716f91a9e57d86a68b7b2be435344c1898216f43688e728b7b1b3c73d44c1898216f43688e708b7b1b3c73c45578b7a38d42ab8e2a8b7b16f471f47d58faa38cc2ab8e288fab16f471e47d38fa638c42ab8e268fa716f471d47d18fa21b4c6e647d18b2a37623e4c7c90da6372a3e4c5951bad))) (q (q (ReplayFast.packedGroup 6 0x196c3ba84dd112a284c3a5878f1492207440d820d0d8d2fee17e85ce97f305a40b6897a97ef2fbc33a4bf58dda1bc42904bf3858e0ad2571c9cf0e362b8a579c46b15e502a60548456840308cc10049e78112279a5f8c49f02f618325f7c157070d2fb637586c697d724643ce4b1f81362c7a5f4c0e101ee2f9e49d89f697cb273c5854231846e08c4503437f8e420dfa5f1c9f5046605345164a2193ee0d34510855897c31c7c39082a697bf34fc3328d4097bb27c40868b2897b712fc2a14ad199460a44650433195a20cc45ecca5318390cc61988c3494a7309c6148c1514a6304a5ebc91f13852f4613f80d502f61d3a32bc6570cba0ad25e7c1cf08222b3a57bc3c915ed2f361de83cf0786281a5e5c0fb01fa0e625e4c12b024a0e6238ec2e9059d164e38d871d13ea27f4288836f0b25150e28885428abb203c2ae4bc793fa131c4b54783881a26ea2fac9fb0f062ac43b145f18be217d41534b2b856218a404680b7809e019c59580b6978b061413b4bc381960a145e0c5b904dd2efe3ee8784977b2c945ddc7371b312ee6140841b04d9155644d855497631bac34186c8975f023c0fd4bab8502032c1364ba9881e10445a24a2b840228ac1014ba7920e234a1cdc9f9073228ac1cd4b9b8a021e02417c82f18de318a5cac9fb133e18d25c8c8e311b92df614081d904ed2dde4e7826c950f0614543412f826e04ba5bac1ab032a190a4f0c9e110d12b5656a88688daf2b5443244a389461b5a36fc6df18692b461988c3690d32b444344b7395a237ca402c8050f8336546d647278e4e116c3e08d2696c31c9c6914b5b8e4e3482402c80515a52b5e6d88ad6968b035c5a24b158a3227d2148c29113e11086210842316292b9e14089e904e12ae655c89fa83e70a04065818503e528e62d18ae886270c4c1b68a38906f27e428188369267144457347198d6624ca1efc7190b460f7a5acc9f1079214ba5a4c31516912c0e20a8b0288d3381c704846508d12abe55789f8871f02441c74b578f7e23125aac9fb133a093a5a9c40f08220a6a5a5c99d13f9033646c861704de03344f84b49881e28c25a3cdaf15ad09e61418279140d2d1606c829a9687069c0c8878693bb1a344ee4b4183ca287259fc1d901db0a040ff40e581da28cc0724b3387d60ef2598c0d70ed52cbe4f08864965b0d841b28a0687530ea439b89f880b7016c2bb89f29657011c02581fe965327c4044870e964f3664592cad31b562012591c9451c112c86471873080cf019c03d81fe809f013c03481fe963f008400c89f5053e029a509c6ef1425279e010801f003218a44f343a99b1e0ea46c843659a7e0d946a043619a8234fc1b089f686cb0d944fb4b1d902a35022eec80f0bb92c6e22f814d08a121e64f88b7b0bfa2d9443c4b1988b2046408f8666962f25fc3c74b158cce014e0fd805304012c4e6358c80840b140c0478204962327c45bd887893cf043c4f34629846618a21f3c35107cd2c3e226810308a92c364fd86830c692c0e1b982d7060a28c201ec18d001a0c4401e8b02961717e43a54a1589262852584c273146609aa3a5c9070e952c1e0e6866c960b24443a54b038536106c3b4446988d2281a3b7cc770ede31e2292c8970a492c065688df087ef023c18e43e7891e19cc57283d707ce0fda300ca6302a3054422845ff8c0217fc1534aff811e024448e4afd827e1d7257bc8ef11a92a7e54f89fa95eb207432d4091812227c2579ca6305820ac254fc783153e1d82578c9f90fc226742e64aef896227da494c917125128b64fa822d145a1d9a494c80d12511fc63f8844c95db1fc422b4aeb80860ac2525c9fb054e247c52548439086261412882b495d317cc4af4ae78a321d62056c1fb015a07fa572c1110226281a571c7bb1269163e4fe84ed0b1d016e02d89f694b30bbc4fb4879865221e452c8b8e95c313bc50e4adf93f61f7c3724aab89e60e4a4d5c7b71c0221cc55589aa93cb1edc4f24add8f6e26aa3ffc7b70ffd27864f088628fa71edc3e9480593c21fea3dfc9e310091b5622d86d48b7b278c22d85bd0f7e34d236bc45b0dad22ae4f185bd1156325a393c45b0e4d213e22d884e8dbf278c36f447193c611c234bc5bd13c61a5a198c9e3066124262de89e308b62422450c9e30b7a2282454c9e30b7a22a23fcc5bd13c6116c3fc8d58916b16f44f188b495b716f44f188ab192121fe4f185bd10fd21e64f185bd10f10ca64f185bd06512b6606e882c90eb1edc43a48038f6e200a3eac7b70fa91ff63db87fc90d329e4434486594f2219256bc9e10f912b564f087d19b6a1f42569ca791bc12b4653c8de285cb1fac17289f8959f05443b64acd8be6234a565c9f1019627c41e6803e9593062c0c6829a8ee31754642476f8ee21dbc15a4aaf8ef62abc3ba4ac782460ac2562c6cb15872a7c3624ac18972062423f4abf807a039a55ec9f9011e140c1c84529850214a22bdc9f9079215ea55dc13f0d12080a55cc91f10560a9a559c185155b0a741394aab9c2237e46fe4aa79c0e298c7044aa1853e02f413846d18b7a278c36885d710fe2a763798c149533127c0bd8353890229d4241435186a20d4c5034a9389860bac1a64a25811e024432d40e993e203a451280ec951f022411a82028c3327c402283db0c312a1e14e8274950734ac4fb8d4d1a9e) (ReplayFast.packedGroup 6 0x2022684cba50cae2e8a52aca551661341e53b84d69a0b0ca44584d039a9a313a680cd7b121933fe28e852299b734dc6a6885710b2336a67ec4f3011e07fa65bc509196d336e6998c4f19aa361c66d4cfb9b12367256dcc4d115322a46478cad15b52a36546877c99f3381c42e8e0899ef2c0c267829a99eb15cc3714bbf901a2efa677c1d9175504be1ff81d5025d00f6008800f007931166228726988331043934cbf988a213a657cc41109d201e169880690af32bc42b4c87995e35d2627ccaf1ae51b7e36f8c4886630cc46244c479936313a619cc33188d0f9e24d83e6896b126425a4c2b985627f256ecadd13f1314665f89f897f307946434b0582de2fe2571c5f915c527761f58b0483e707340f944c9882613223d6c2910f590ff635789dc86270ff41894141827e0502059ccef13e901ee03d80b295eb2bd44fa48a191423142679c1df010607ea678cd9d1af6361a173c2e7059d2b6e56d8c50994b32046524cef98c62bd2629cd7b1b0522ae4558c52935b21b44d64ced98be231a675c8e907b6198a450c8a119d3175447f4c2b97c230aa673c5c10b0932c66a58cb099cb07845674cd3974a2e8c66989d299c70b145134ce199ba314266fcb731bfd33763a488fe823b047458c4cdb9b3a35bc5a38d8315aa2c9c4d54cd99932313a66bce0718063822498cbe3126130c66188c4699ab35246584cd3858a195a668c8b118bd333e471878e94ab0824101422794aa089a666cc5f18ad1d2662f88c88b131d242c44ccb9a3e34ca664cd83198f35246588d6e94e329c46584add933a2b72662cd83164d330e64a8c529983317c62b8c6a95a3171c2c249ad935a2b4265fc7e9133a27ba655ce07195638223a7c6eb0d061b1a275c28f07c213aa2b8c0bd05021d3a2aec5710ab90f7e2e083de921324243fc8cbd921632ee1ab8d1499730f3c3c04cb789ca136a65ac905121532ce44a8aae849731dc1258c788137026c1584437886e27ea61ec29504ed2f3e0e68ab294e334ac4fb8d1f1a6629c256ec7e90cb528be2b982b4826b04d45e749e58a3214443ad424798ee091c63c41918322069c371480185860ad2285c50b145d139e400858889c313842738a069363241c46c49ab987a2dcc4d589e513611b463b887470da12b4661e8adc9217355448545bd8ee21d1c56885bc91571d1c3b888aa90af355442b45af9aaa16ba34bc7470d2d24263a38771121122863a38771114122a63a38771115122d63a388b495b71d1c3b88ada90ff1d1c3b8887e86531d1c1944c5f8ee2175a56cc77115b103763b880dd1897312c62f42d3987a0b4a2c4cc3d0b1132c66aa8d5c98931dc46244c478ee2311a657cd551abd1fe63b88d550e8e34ac3fc4cad8baa3182655cc030586298a498c9f5029a27d4119822b12621d9a0e2c9f913f61fa410682a7038a24b2106c20d043218d2654cc05194f267404789f8994b23cc6294c9f826e306a059c12b01660ac2216c42b085a0e4a63dc0b1040531c63f48c7a987f04f460d4c3d9caa2c5472b472598e21c92521c157162a1142125c23d13e9091e125824705611dc661e81db187d10ee4fa8c6318de1dc221bc43b148610da64ec6290e85324e5808dfe991719c46454c8f91fe3142645c629056202341014c8998ee08ec63c4c87853e05ec14280bd04ed19865d28ba30cc2197c5044c7f8f0a0a9a5f3c14517cd08be314822e96231d1c5884af598ae31ac57a4c7d96b634da63dc9f918eb238c2e64719901e1c62639c8c1119618ea636c49f090531a6289887b1102256a388c27f03b21bf216fc9fb05be1c44521843a98cb314c62ecc8119292aa6554875e98a72b442514c5195a21b52627cad109493116568884a98832b441be490995a224223fccad10ff130be4fc89a30cb52aa6554875a985b032c4f84c2b93fa268c2984c1b8a0607ea602c507133e07ea601c46b08da0ac2519cab3146626f2386cc270e1a30a257ac5d5190126c66f38dec90bb11b457944eb89d61e0239cc86110ba1d72399caf506e627e460186698b4603dc26684d309e227dc4718be913e6132c06280df01c20afc4d287330d121ce409f867b0d0210cc33482a70b6e12642b189b08e6727cc4fc85a3134a13c44718bfd0e661bbc2b48c048e6727e42d189a50b5216dc3758a190e660e1c258815708ae1ab4531846113f5300e2658af509a627c42668017002214741b989f901be038407b82bf0122260e14081fb027e27dc3c184b10ba2126417e8c031306306a601c499096204fc6018c1712fe306e2a5842308ad305e524874a980704fc5fb84571232108c4fd4a279a7e350417a8a2697fb1e0c52685d095eb0dcc26580c5063a27ec57a8bfb827a19a257ac373002e004428e89f108432fa426684cb09a6031406f80e101ee0afc5f289f7063a27ec4fc88e313e62fec57a896d130225fc3ba84dd112a284c4838ae9180e2fdc4ee867b180604fc4bd8a33086610d4160842095eb27dc5fd8bfd15e9301e52482a7101e2362542c6cb150a1b22602c6c717ff12643c14af593f2238c483874b0f1e17f45248af502d60594602888895eb27e447189f317fe27e44718c0315ea2fda602c9690a292ffe3758bf914252bd65ff897115e9300e4f9867703f225ec29e857305461e1a5ffc6c717ee206c4b8891c97fb27e447189f312e6)) (q (ReplayFast.packedGroup 6 0x12c43c1842508a627d272ece5704c6396e29389f49cb327f472b840d0316098c0c6889d13e9395e57789fd081a11fc06689f911c639562fe814513611d963b289fa90031c344004b9b91de235a1ecc3d917351d9609f8afd156e1d925d3c9cf174d394e4838e5504cf27f44fa841d04d2099c49289f91ca627da72ac9f101962f9258fcb1f13e9394e65985d0991312c46444cff862e1742644c31708fd24964fe851109a9227667f89fc883b103420e43a19b1e0e846c8441d93fa273c2fd8ba90e9509864fe89cf124900b60168261080227f2173c89d1b21098613080d717c909860168be501b2101212cc41d083e07ea100c13b0401084664487290edd00b6729802d019b0c5c4fb402d9ca600b40a2826904ce098412c8be5120e27f44f880cd13f2163c26389f509aa04dc3b682110409033647180cc85ab0b5417347038a7e1c0a729c2690b0227da567c137159d39464ac875c9c9f0bf423f4e4d839618fc0d582b4954b2a9436046bf87ba1afa725c145090a2bba724c3c90d4d391e2b18dc89c6713441e28e329c8b0cc471fc7bf162138f63a6847e9003281440081248e0f1c1c26f4287850e1e026f0c5d905820b8a691cd2313f9228e04788a29a47247c2824215842a348a558c9591bc1210641e8ab1108138ee4718d1a9c730c5c5fe4e378ef60244073452d93e214b25accc2d16b138d6151822c8ecf171c3b34a9395260ac2719c0d516651c8e19a8722844f089c3514de19bc227ea683cb251a0334046cd45b5862e16d2654c08f03f632a4279875a8d2727f4683869295830c6c5604e31882211fa2dac36f11ed146628885188b37166c2da87549c2707341408a8e9bcb05b40b58d089bb317544fa4c298d06253c49f4937854e15d449b46df8dbe309c198847114a330045288c28875727e444b83aa89230f342484a5583c6295228cc51913f92a3654689f89b43074c570487f90fe376265bc87f1bc9077e70989fa8383077c0e04cb3862e3682638ccb713f9269e65989f88b2331c44fc41e7882e079c56744d593fa164426a40b986ea02e2226c9a713f10b8e1718d8e81c7007400c812481b7036c071844c9c5f0d340178342949b11fc526848887970a0c1e54ad795ae38b66cc8d9b0e6e359c4864e038eae104c2e74c6d8f7e283c6a88e031802307460984b918d938ae5dd8ad69c530b142ec4e278fd21b9228cc51912662adc3af4e25959211fa711c9f9011e0e4c1cb80ad024602da58cc9f1007e370a229c457148e114a35fc49d17350b8e6c883a90d7d04764fc82e3106d045e58c811d022e199a710c221044620fa6e6c3f9062e373244dc89b0ee5387e16b8b489c3b2aec28186e49c371ac45d84e1993f61a244cf824e845f08bc4fa4e15923e27f26ebc99d1bad02e604280b89c271a244cf8762961b18a42e384e88a9b2c342a687609c0b073413f86709c071bcc6184cd1982627cc60086f319a137de3a685d09beb02a42264df3894e12bc5724baf850213cc0ec8bae9147076427980ac913b22744518a0882a314440a84df18e6e359a6e2cdc505611c76168871c9bcb37646614d7793f2238c4fd899d12b231c46288d7685b70b9416d863512b227ea1acc3590461378e04880ac9bc31a245ca4ddd933e247c4c84ddb8522106c3534d518f7e27cc60a8c1d1aa1376658887bf0167307461880b29baf27f44e787569bab1ac450c48f78792344a248c8f70792346218fc491090504be1fc812f063e264a6e8c1450f0627da1e8c3d113e1070600684c7010e1daa092cc2718521bcc4f981c10249373e14081cd154129be24f8a6e9b9b125c5374dcb959215c26d6c5691589362e6d68d8b0bf22c826e4c9591a35371633382eb08ad36b66d683f9127537064fe899d1b81370e30a80b689ff124c14784fe9b83247c3ab4dbf91c617743c743cb8a020f2a6dec5af10b136d63148db385d6113a1afc62906be08c26d6cdad1b162c2a6d6c9fb1b1626fc2098d7513fa26740df87570e5e358a6c5c9cf13fa10346c54da38f261a243644d3d920e34f24d3c9a7112631c26c5cd8b1276241c6d0c14511c6185a6c6c6ef0d8d362e6ba8d85939e27f26bcc9a30b6d35de3f4899d1a36210c2b1891f161935d620689be8c0b224c3024d7385d60ac26b5c9590d12152a05bc629016e0ac20dfc9fb12b219f448c854a824b06fc15840fb824a03ea6b1c5f9120e358a302c88f0a2615a430240fb81f6113a6b1c5dd172135865928d5f99923662385c80f0e150a265038231051207fa508cdf90ade28426aec5dd1085354e24c8488951b16dc2898a8c8e071c0c3894cb7881a32da6a8ca0f14f630c26a5ce170ff9181630286c496472c8c7034d4983be1eca6a3c08901dd35164dc81930d8d02de04480b6910b17044424c6d82ea31b269ec8e30bba236269dcc551626330a698cabb0c6913ae24d84ea941f2d5c6188a0f18652df605e8b7c9a5b2964442461584661852693c3e30ce5185609d861496fb06141528b7c9a4b32046234d2383f218d2690cd4d10ad346e3f4883a9973289c1618bde89ff13fc65c491d8fba2472455cc63115532ce2d48cb29a3327bc42185cc9a2f366456b4d13817e2cca5e1c17b178534465b08d3699c7338c5ef4d0f8582144a05cc1e90171263e44a898e826b05dc09a4d0d8a0e267426b4d0b900e) (ReplayFast.packedGroup 6 0x7dc3684eed94b23aa274dce9b08a93bae1408e4894370dc450d4ee9832a32da34bc6971861391e2d7885a92430f441e68e468b27164c6c589f68b2724844fc8ee9081a164c1304ee99242264c0664e9b962a34b42294115822a1dca4cdc1ab1372266a560c8e31d11248658589cf13ee362c4fc89f513fa103473a8ac1124128165f98e2889fb124c27e83dd050d194e06e8e9a87032c8c75b83810ca51c367598c8e832b28143868194941b3ba4450441f883e2832774c94b19a633860118021144d2fce0b2816717bd252e0b6816f17bd0ace00c801b144d029605282b2832b2fcc092418f832a063c41c46539c0e38245918aa71296194a490cbdb1241230628987e711d122ce72e8ce09087230445988429dcf2964445492b94c624aa772c51d18813b8e6588d6e920330744804ecb98c63b2c4fa4ee1853a394c13b4e97999a3a5a76fcd671a053b7666a8dd69db734446a74ed99b1e0e9c6c84ed79a3a3ac2765cccd1d953b566668cec9d6334e47584ed3881a1c52768c5891c2e1f4a477c8ef0792236a395c9f30dde1caa767c9f518c633862ea8ce09a9f340c53f8d4e9d9b175469d4ecb98d63b262ea8c649d8f143c2848a069cc72c5458d4dad92b22ec45098dad0569351e2588e62821b27c40868d469557023c5554e798026003c0bb8e789af335e44fc4ec58e1e03bc749856d1a35358e68e8d62954b284c15a856915493b0e46a814517fa27da728ce5113f537563c98dd49d8307b45644ebf92b2292a75ecd1f0db13aee15182708e0f13b43834eb98a12139474045058a0a27f204dc9f5013608ba75bce0712963822513ca2713ed3ad63798d050e913ace40087489d63353c535cd2b1a650d162ac8a6b06892e9e2fc8ba697970a443c9826c8b8b06342e24a93942a122216fc2350cce0b7a0fbca93186230cc5298e5c83eb07d40fb80e697932f245e5844e9c93023c7244eaf8baa3a72756c397007e2b1a480cc3114f60ca2470c90111c22372755c40f05da0e1a754c4b108a5277e4ac89de907f0934128883e86c7131c741435986b20d8c314435f99b239ca1acc35906bd3a965ab843a9d0714440e98e829d4339743a44e9d98c21d2274bc9f518c617546358d2486530ca46188c3314a63412732ce9f1cd11efe56c87be9cc32c445ab87be8d2f3a7c34b4d4f9a9e313a6ebcd4f190d215e6a788569b432d847304d3996c234e25adcb5b1cc1358e5ad8d38988f320c6234cc39906330a36fc6df18b1354636f8c5a81bb1b7c06e4331866231625abc33118b52c4619880dc8da31b4462b4a9396222d5a194c32916ad1f6e3ed82a6926f2a4c4fb48ab939e358a3c0c7810be917c62f8893690ff21fc4554d13860e344a2cdc5f30b352b3e6eb89fc839f073c5674b9b879a2e6a558cab113f531b60b08dc08d7f0a3c35f4c4187f63682072c0e513e12aa655489fc910b241c4424a0f8ae6262248ec9f90e322474153487989e216da125c24b141e27cc0c28c8d182a1b7c4fa8e9d053a310466c8ea11aa221e43cb4a0f941e1034507871b04c1283e12589f313ee0c2449d4211983a0844618424b849627d23dfc82f1cc9092e4fb8ea5171e0ca43df8331061231b474b8a0f1ca632346208cd904962a640e68dcf14662e3c1948cd0941f3a945c78329141e3a9e1848a98941f2b8c5074e6d850a39b2507cc8d0f7e0cc46008a0f1d2e310466c824b19a20a740c287969ccb39946204ea595c63a8e6e789f49d43316c21d4e9b93ea318c74d4e9f86521efa08ec9f909a20472125cc5b18ae1c92108c24b01c61c341084e9d98c627d406e8e9b8baa20c274cc3311d2f037474acc5b105d398e1fc8e629d2727c419080ea8383004c0e04e918e662d22747c51f0a42185a746c1d313fd1d4e28b87529d17008400c82810c5202240e687429d13241c30b40458ada01143614e759cea27f2102c13b0c520812743c98b1a31306e0478c1a9d0b273c5e74e8389e63a0620684de996332c469589049a270f346894e7f87da12f43a9411d93f20f6c08e4e7d831a174273dc2bf15912f6e1768bda954b2a94363478193f619f454f87df054d0a36280828d078e1e0255fc9f1011e0f6c1408abe9cf310144b7466d811e19b273bc9fd03a639d620689249ce734ac4fb8e6110aa32ec5ad4e719b0629c46b7431f89520c7a1adc35b06b139be4f487b29cdb05ec5e04e6993e6304c3798e369ccb10ec66c44af894e12bc5034e2f9c5e0ac2714ce2905c50b9e1738d8e9cc70bac22e84529cc3214c6958d369cbb2c444584e37983a30c230ac5030c2923a64fc85cd11d238da3b5c0850ed5391604883f699b70fec5a04c85852a0a8450347ef839a0a0413842df85be18a23edc7ef0fb631fa637cc6f190901064fe8041164b10344fa89ad93fa0794492404193fa1034020854993f615244fa40419cbe379c72e8e5700822b2406f80e113fa391406e817b0de606146098c0108e230746188c5b105e396443c8cd118ae1c946468cd9188a36946bd8e171c8627dc3c18c6313ee12c46958471183a30c44fc87371aca37e457a8cc316c234dc4298a830b5e313c42c8d87165e36745a38b01135626b45928e071c12280c6cc894d08da360c6b78a711972336c68e8d15065e28845c78d0913ea22845bd4e5f9cba395c0208ac901be03844fe840d13ee)))) (q (q (ReplayFast.packedGroup 6 0x354472e8f2119b231f47a08caf16b61bac50c8291178206347bd8b8f0c6e18e4550878713d61a3415f8a489ef735ec68a8da5196e282c7928797168e270478f88a118c53dc64fd8d3d8b0e27d2637c17b07f225bc4fb454799b627d44fd81eb13e631bc1efc7791536273c3c483f913ee27f44bc81e513fa238c1ef8d3d0cf6151c73a85089e273c4c3cb4c6f99b627d47ba873711c637a44fd89f71a56100c6008f7113f627d44fb8403180234ac66d8f751bd2079c6374f719af205a45f98df90ade35ec74ccda51a2a32340f584711cd23a6465788551aca36f4597886d182635444f986f31a122dec72e8f2119b231f468189c1168e324c79a87ff1a163b447058a01164e360c7b88cc698df15bc1fc8df91af6345464681eb182611c47348d5118de336463e8e99195e2d6c4f986f30e6e36944838f7b1cc72f7c65c8e6311113dee7938797168e270476e8a0b1ef33b2c7bbcd051ed1079e25883f903ca13b428884df0e6605461ba8ac91e16079c306842302a13dd62c389fa9ee7238c40687dd1a312aae5ad8aaa99b7336c4fb4f7194163da465b4cdb93ea27e44fd8cdb135b27f420089ac9edf0e8476c8c8499b7273c4fa89fb1bf227e46bd856f1a2a32342018c0108e207ac7348e99195e2d5c21d8cd916b627cc3798d671bd236946098e79031a062c66d8f6d9a56322c7658e5c9cf327ec2c08f57062a296c0e7c1cf1771100e142817b12f239e45e084030835336e27684c719b53d5e2c08f57161133067328c1313e630043798d05198107ae0f58f6b83e627d27b4cdcf171d3d9e5a38797965e200a2c9cd831e9d07ae4fa818503d627f42c987969e9f2b647a74f6593f206fc2ee8d769ec71cdc67d4f618bfa26c27afc9fd133e1d2c2fb85f31ebb348c38f8a4a8f2f0a7414087971d0a3d6e2fe874a9eb33af478f4f5783c2078c3a64ef9980211c44e08ee91b1e36441d48a0b114a065477c4c8b98fa3b6c5058f291eaa2cbc1598bf31916200a7a7cd171e9d3d564548b2f198e3c4c4014aab9b7a3b5c55543a390de0e8a7a9c40d0a4e12c47504b299e622ca46854f5195922f027a7c6d71007324c58088029e9b1e9c6f3470d99c2252c79e870c95d73cf464748039e6a200c5754f4b99be21c47978d0b09ce3cd46a58f0f14012aae4e08aaa9e932d1c7a3cc931e69037677880dc9e8b3cfc06e4f438dbe03727a0cd5101b93bc67788d509e7f24046a84e9d9bce2aaa661ced51d923a746614f3d99c20acc1234f3b9af62b5a774c9c11e1a1cdc7744ad79e363c346c18ad69e733af47714f238e6e3c8a2d8c9af0b6213c279bce5300813ba66b38cc695572d1c56a887f90da3cc443f8d0a87473cd455583a2965324ac5008d4a915335ec79546d19daa311a34bce3f0d2e2d5c58886d1197e33645ad8dbd1e52363c6c883a91dae2294774487f99263cd449545bd90fe22a468f85bc897b12f41508b289de338fc7788efe9203399474f89009a9738446a548039c1e200a555ce0f15553cd67078d4a9e67347c69c4f319c2e3bba797ce1710e91ffe70b87fe9e5b348442f4f2b90ae217a794c5af10bd3c9e69088589e4b215c42c4f2390ae216a368c6d10e493c8666687249e3f32c46eb4f1d996235c278dccd51ae1242648489f68fab25e44fb42058faa27ea011c023040931be63789f4868b0d144fb4c8b9a0e2d1a0cec40d14dd06660ce8199191524c649882b09e33113c09583908137006404d4f1797c20ff216bc2d710f11a5e34b8efe94df0c245374e2193fa267c48f8530956f27f455b875e9a0f38a44e04ab7956e1d6243cc36d16911cfe4fc899d0e7d1f566fc856f10da1f5241fcb271be2341a2e9c83f1c42174a284c9f907f6144443c44e389c614247404f15874211a2789cf0d168d3c46254848d09113c3e2b78de69a0f243c6834f0d98a63622780c14504f317444fb420186c20d94780827904013c061b28ce11e010ef626883c5077928161598a04994b27d463185d5148f291c652404f809e0ac2785cac90e9a170a784c5bb0b093a8618b837906ee38922c3c58713f9291e6098ea113e5026e4fa829f039a007c0108b1f148e026a692cb27199332e46644c479a4a3abc6234ea198021bcc7504f07831638c2782c18b039d1f564fd8de90ade1f52781cdf910e11bf613f86fc9e0307341b082b304f22caa77fce3f1cd13bf66a8843a96530fa43a94a11811e00fa3eacded1c1e284440187d515d7139c685437f8b8217cc1bf40e981d22ca45754efb92fe246448b8a4911a53bc677881f69df338dc69d4c6f98c63a94108c21118dd24fe49f846115d907ae0f5859303db28cc4fa41eb93ee07ac0f681851bed05560aa8bcd87c62f3277bc1211c510e8e4958d0a873f0e7c1d18a069deb24344024ef385da114a778ca7b1c6d1a5e1948a7b0d2d1c0e30286810e062a12720c56f1601367e6f68d9e900b3664402486f96e621ba580cb0110dd367e5808e009b1336246cf485f9b0e217a56ccd871b3d20c656c883096232c4441740dd81ba20ba43ace4110e9200e720880289cf39042734eef9c8621d2555ce43100524ae72184e68b8b24ac4fd42df85be27ea102c01b04090d6e55589f886b30d6c1ac459b86361712113c22713e90a3624e828c87ff1c842cd41cf87fe073a636c15f18d93b6e76d89f68da3) (q (ReplayFast.packedGroup 6 0x1bb43da81f083c3379c3cb4127824e38ba0efc9fb1bd215bc3cb419b93fa13cc0ec869281bb27dc0f0891312ea37e427c8de7133e272c4e289cf13ea280c0b5816712b207ac4f986f31a2a3694609871903be07ac4f9871903c2244c4ba8df909f2379c4e78c8d13ea280c3798d151b4a304c209897f12fa247c15c8a391ace3bfc77880dd195e35ec21d8cd916b6066c6008f6c83bf17140ef8d6b0d0e24744a489431ace0ae43308b7b1dfe30ac4bb840d1dda2212615cc2b180239b40cd80c716a530ae64680dd195e3bc421d8cd916b6318c72e8ecb1ac63b5c61488a11ed130a675e8f3911523c4a0cdc4b102f6183471e819b19c925d64ba89f6963b256458e891c9797256448f8b1d934a158c3a7497583d6244c4e789f5080613e44f981e107f2267c4ac8719163a12c41fc8975123e0ae44428a591d5210943068489062a2b2258ec9df17c2247415c8ae909620fe4782873b0e9a393c5d849df92b224a43ef8a5918523aa248ecf17054d244e4fa84f903c2280c4ac8da503d627cc4fe81e51a7a379c73a89f911c60b9c299c7791c363a240bd8f0085cf27f40f28e7513f21cdc6b28df903d627cc64680411cda35ec48e41e193ea244c4e78dcf0a6613e44fa891303c2267c49c89cf12b21a240f589f30e320ffc525891f05761c7c357854502ae0b9c34bce6d018e106c1b185310d2d0b9e68a8913139e32340f58b8f1cca3a7c4f984f90a6607847308c131e7e10ec66c8b5b18c6379c4fa8df90a8e359c0b285d902da1dbc6f286f31b4a30046608b7b18ca228476b8f391c8e3c345978b4705ce13e429981e1122607ac4f98689133e27d44ac871907fe292c357891f0e3e16ec4838977081a14444fb8d2d17ed14ce4fa8913139e373c27c89f5122607842a38d6702ca17644cf89391bca273c64681eb13e61bcc6d28b8f0df2318c29988b5880627da299cd1518263d146578f3f1cca37e46008d0516f63c8465b8cd91b423b5c72388a11e723c345a38ad505cf3d2c5938c5283c3244c4e78c8d139627144fa81eb13e61bcc27c8d151b4a304c5ef82e71bce37e429981690ca632bc4ef828502f639b405e80c30bfa031c5c78b53120e1c646848e651e7e10ec66c8b5b03c2036e0f589f31cda02f42b980c3018e2d4c0bd899f12b21a244bf81e50a222ac458487df054626244ad85c11496269415d85450322106c0ab84bb01b629320f0c5a31ace2aac2e08ce716f6256c1c088b505463b2c1398d631dae07847aa8a0b0d3234a2555c1eb13e61c644cf89590d12292c48f82bb0e3e1abc2a2841b0a62055c34bcb150d2d277e68a8913139e32340f58c1309f227d417389c5139614cc3298caf18c627cc377856902d237e46f38bdf133e256434486f31b4a300451e86c708e22dec14882fd0d661abc7348ef11cba2f04525843b1d2e3b2c05e85fd0e422d6c6b18b8f120e34242e08a390b0a256c4508d6707020a8c75e8f1f04e607947aa4699896238f22d1c9590d1235ac0df8ab90b4625f44af46979d5627da299c4f912260b9c11fc99f12b21a2415a87e51c321a643ae897512321d442b18a4b0b8208fa230c92f1ec90b9e27c8913133e272c4e2895903d627cc1fc87d50a66244c4e78c8d03d627cc37984f913ea0fe43ea8c0108e239a46098b7b1de239747908cd91bf22f7c4e589c512b21a2468a8da509fa35ec2308d670df2277c0b485690dde28f436382910f420bf45e080bd171e342465b869718c63b5c4508ebd1e723ba46c18b4715aa3d2c59382e713ee0b347b78f5693bf07ac4f984f913ea244c37c84611ace35ec68a89cf191a304c1fc87d501ba32bc3798c0108e239a47788e5d1e4233645ad8df917be36942ec8dbd1d963b5c4e08b4715aa3d2c5938d83130b331c381cd2b141514ce4fc892f089a3dcc2c888e30fd226944478513031e1b8438185330af215a4428858c8df3079c4fb446187f21f544ac868911c61fa438589f703ce12c412085690dde261436381451c9d09063f4899f0d120ad428986f9123e277c230824112520a9c61589a514861512489c9f509f227f40f289131543151c4c7ce7513f1247668a8c130ca632bc4f986f3180211c47348ef11cba10ec74b8ecb1555244e4fe84f90b6f256434481eb13e616dc39ac9f50d5b27f40f28e748b6f27e44d788e30fd21cd42db8d1913ee1abc2b486ef028a1ab2421c5691b1908fe11f8843110d215647185b68e6b27e4497859111c61fa46ae46f991c6168c43b46ad97fa1b1a31bc9590d121c2451e86c705fa2f2a2a3c9af11c61fa44c744f993f637a466d89f50a8e31bc7b884f9120e27ec66d89f50a8e3dc41fc89a303d627cc34086eb11c625fc4c0851114720ff44fb8c0703ce12c45df891d15da1fc423081570e6a1ab227ccdf91a2a07ac4f98dd5191a304c60084711cd23d046578d510e6e15bc37c816f13ee34ac6a38cd309f202f45c78d051e4233645bd8b5b18fa3dea27cc16f13ee351c66984b11a56238c1fc8df91a2a07ac4f98dd5191a304c60084711cd23d046578d510d021bac39b856f0df20b1431b81451aa6393c36382811eee15b458e881d16f63c8442a8cd918fa3dec5c7810f09f2244c6174637920e07ac4f98dd50e6e15bc47188d916f618dc17e863985022f0231bcd1503d627cc6ea8c8d0df230042388e691826) (ReplayFast.packedGroup 6 0x1f618b84b11e0e12f44fc80cb09fa0fe41898f0b09120dc40f1808500fa293c34a857b0b8e0f8c22c8a15074e3b9c754408b93f6267c3448959099e0bf416d8661117e234446785f30116292c48f85110e3e0ff44c885f503e2094a045c1eb13e61c640228317133e1a244ac84e312b207ac4f98719008a0c5c2588f0713f20f2417e818d0cc2134404583f906263c2c24480850859022e4ac8689133e0c5c125808b10f2103c17683ff05ca1142271ce030b021c8404542db93f625640f589f30e32011448382fd0cc2138c20789fb0d12267c43c82ed05ca0b6c7548e510c6e247a271c9fb12b21a244cf8ac905260ae439a44cf808a121e065863888a33aa45318e5086ff12f418b80cb03ca0dbc3c1869509c6349c527429393f601141e480cb03d627cc0c68ac909a20ae4042807d123e247429685c71c32195c2c2424b93f6267c04582b90e422b24701408b93f6267c7ae4045808a07ac4f98ae30115077e1bf8ab88117077c06e808b13ee0c242588f071cfa05361b189f481eb044c08880f515ca3b1c73f413388a23aa40a68d72824331f4505870a811727dc25880dd06123c1c045840f0836104c4fa85a90f4e27ec3448045133e07ac4f989590a6e1c643cd8ab10bea38643ef8829106a2f8451e853105221e841498bc105fa210c32981330a9e148415a86551135022e4fa8dcf01ba077c4fa89f70962121c6bd83091c9e1e9c4fd85a912b20e3464681eb1826300423889f30de638dc77e8cd918c61a246f38df906ae01141258da5171e241c1cc8da11a56344429b87191ebe0cf44218b7b1396022c2fe85a31ace353c796873b0e161e5c6658b47114227045d28ef71745022e02280dd0f4e27ec4fa86891ebe272c0f589f316f6210c38c8537171e0e646098c0108e21bcc71b8efd19b234441258da1120e35ec6318de71bf20d5c1ed8da5011601144fd899f0be61cd4267408b8b46022c6b3870b1a9e332c79688a10f2e2e945d18b470242341a39dc3811e122a9a39ac163149518de1ff8a62899f01145f089fb01ba17cc5eb8e2102ae2c547558281099e2b22045c3810116161416086368e1735ec76e8ee911523d9a045ccd71956022c37786c705021a9a37cc0910d4d194e4a886f10d8d18de2dd8aa68b53037412bc9f71d4d077e06e89f7008a07ac4f981df0f4e27e438c81bf04ad14266b289f9121e36245a389e1177a3d2a26ac9f708331e9c4fd42578d1227e44d1892f1d7d07d648b8bca83431a244fc895911c61fa44218a8c808b011439a40b993fa02e420c81e51b96005c5e3403d80aa00f2049cc011d6901164fc809313ee394c06e830903be1a243c981eb13e61ac44fe89f503ca1034288819d12b2174426d83850342011412b851309aa16a467581f489ab394c344879303d627cc35889f9135e2fc44ac8da30342011426a41df93f6077a27cc7a713ed13564608a1288c327cc3778cf48733318c4fa8cc11d910cde42a89f885cf352c12dcdf9140104ce3408bec8127024c4fb80dd061227e41ed89fd03d627cc020840d160612c43c185d11cfa3894783849b066e0cf42478ec1098e021467b84d50732039413e81331d8d024e4fe89f503ca077c4fd87e9135e238c06e81eb13e61a24728840d0d5a16444f7896304b6284c02086370ada27dc1c6833b0502024a0efc9f70f4e03760ef80dd1615077e06e84f913f20b9c0ef817b08c20fe424b8e4b199d118627c846113f9077e68a8c8d03d6304c06e84f913f20b9c3298caf13ea37e469589f70e6e35946d289f318021bcc2388e691af63a9466c8c7d16b636f428481df13fa11841fc89f913ea268c471892f0fd225643858d23123e277c5f041df83be2d1c4e08ed71ef114264fc89fd1346269c39b88e31aca36946bc8bdf0ad2340c4e08b4703be24bc4ac8d1b0bba1abc33042e781ba13e44fc88e313ea0b9c73685fd1d850b9e06e84f913f227dc258840d05ce238c0f589f30a121d2c66787190be6051440682a71c9e354c2e58a19103a1cec617450993ea037427c89f905ce11846bd856f180207944d189a71bf234ac39b88e303d627cc2848bdf02d215a4377874b1d3217f431b8de88cc315a437789b51085118623089fa8b8b341466142e793ea161c27c89f903ca14442d889a71b4a07ac4f989fb1bce16444488041142618dc2b48aa705cd13e639a8be509f1155658d8dc489f3037427c89f50e9617f473644f983d627cc68a80dd0e6a32344fa8c13180211c43798e371cba35447908cd91e8232bc5ad84f90e3215544fd856f1bd21d2c2f98df91b4a34ac6bd86610e3e3b2c6df85c48cc327d406e873503d627cc38c84f90aaa27ec6bd8d2b1a2a32346098c0108e21bcc71b8e5d1aa23c8466c8f41195e2d6c2b78de91bf236943308ea3171e32340f589f30de6304c60084711c6e354439a80dd16f639747908cd91a2a34ac63e89f50e3213e42aa89fb13ee351c7a08caf16b60fe42b78de91bf2268c39b89331636274c7bd46619ace322c76545c59ace322a2aac74b0be6267c3448959123e348c7af89e517c20fe449487df15de24fa27cc73501ba07ac4f989f50a221be43a585f30e32241c29b89fb133e1a244ac891f0f02292c127871f0d5e0ff46ee8843056a27dc0f8c5bb136e1c7c357879d0d1210345fb8a4314b2251444585550f42))) (q (q (ReplayFast.packedGroup 6 0x1cb4455428d821a27f44e7817b13ee03343a280b793ea0c842fc80b713e61eec0bd89f1124e0a8406581cd049600f4064c0cd120e18ec02d80c9050a27dc146808f160e04d42688155063e281a3a2c9f91c0626744fd83f912dd15762ae897a819305f40648a40816f27d40f989f0803f006400f8021016d1d0628384f3125a07bc2c847178e2e1ce637989f28e6b19b4530439d85c20e7c1ce471793e20a0428682af13e91c2e17e86b104d9078e62681e28df3241c673450b8022005400b817b0a1627da329c5fd0bf209b2316c5fd0f1609b22f8c5871d39171615187bb161116d62fe85f90a510abe0c28ee11565019e1cb803f00ce2b1a05ac2810196039a052c98d0be1027e05a82090096027c05282ae86b7304c6008d05189a0ca44f986f31e723b3a0fac3291309078e663870d066d04364f8803d03b20a04065810d13f20dbc27983c919fa023c4518b5906b601a4756410d93ee10342588ea113ea0de44fd89f103b2103468689f712b21fa4258810d03e63a0c0f189f319fe05ec2da8683131607d472882b9129e3bcc56445b58fd2144c63a410d93e23dac4f889f30d5a04344f98573058216d40ec89070dde11843c384bb02ae103432989f305261bbc2da810d0ae6033425a85c50f0e27c40b38169120e18b40cf86571a8a1b145ac81f90eee27e467786f901960f342a08e7b14911be6467899a8b8b16d4086829308c212ec4f986ef120e15cc16089f1007a0764140863f033e17144fb46538c7a11664fa8511161e11622e2c40d0f0e055c18b84b50d8e04fc4fa8a8f0a222c3c49845b593e2076414080cb0546158c5e289f28ac70a8c3dd853c821b27c41bb81d90922043472d449193f216d44fb410d86f227ec14080d50fd2267408684910ada09f42b4851311d1124608682e98e160de44fd899d0fd203344ac89f707d616d44718f6513de20e415c866513ee17442588e7d0316171414d410d86f227ec4ac8b7d13e61ab41e881d906ee0de44fd899d12b23ae43f486830eba253c4c582c5021a103414080d50ada09f42b18821123e2b7451282b90df203bc4fa83cf021e37cc17443d18e9e0c865e889f4821b0de44fd899d0e1610343f4895906ee076414080d50ca60c841e183c9079e248424883d10e821d1468d8a2513de0b14341891f0e720434762885d057204440878eb913ea12bc17446538fd2256432942e99b960ba4229470b86ee344c4fb46ad85fa1ac4677437993ea31041bbc37706f22b2431b469993f2338c513889513de1df42838de28cab313460084710de638dc32a8e5d1da9195662686df18021bcc21d8c471cb9194e57f86a71c7518e64fa851117c504362b6810c8c6f33fc4fb45c585da0d322d8c9f50a221c7405344bd8baa31346468dcf19b22e3c25e8eda8b5317f42fc82708b473d64614411999ae0464234457b896238c229bc9f7096227e40c581d50a6e2eac14088e31e0e09b472a45378026003c5a989fd13f2062c4fb84b1191238c40a289cf199d14b60558c7a8a4b00f4291c2810276306c286c1cd13e9142e5a98698897b240469d4329865227cc60986f30b890f461e883c9097a27e227bc8ef01cd138e0e68a8689c3075464f44cf93f626744ac84bd93f61fa474344a7989a3a7c1988e650876304c4f98c010de6341436840bf817e0f24075449393ee3b5c1848d1486b727e41e4835a851f023c147850103fd1166314876688a327ec6f38a0310fd10b62b78f34874f324c4388f311a1624ac79a8d4b1c0e38245018a0108da34921d1cccb1dba32ec78f43999e4e29fc79240939826024c4f9419193e615cc0c8898881030204263437f8ffe3b44685433799963ce465d8cc684fb032c775424b84fa30f20f1c1e50a45011666f81e2807b092c022803d052738e44fb403d93ea092c28881e5007a01140f589f30d621e4c14982db93f216c44fb83170f0612641c28661066d0a4e01e825393ea07ac4f98ae30d59092e01e820f83d627cc57189fc807b01144fa803d03cf27f40f28f5313ed078e1d188711e1e2ca201ec9f51b9e00f2042c4d111ed00f64fa84cf007a078c4718d15191a27d402280cb1cda300423881eb182627cc3798e371cc23bf466c8b8f07323684483873713ee0c5c2588f07097a37e463182fd031a02144fd8de91a8e15bc1fc8d7b0912354c246866103ce07c6258831707f21224249818d1e0e12f406584d10626293c56489eb07c61dac34a85c71526116474d84f70a1a3aa41078a590a4a222a0f3cd651af23b5c723816f16f6334c4508f391b063d3c0f285110a3a1a5438b850b179a1382042c1eb13e60bf438c84b1008a0c5c0ef83f9091210940d083f903d627cc17e89590cc2151c022831709623c1c1e481e7062609045648a190e9e02146ed41a19d5224bc0d08a5903ea24a458e41df92b21a240df81de83c727dc01e81eb13e61e9c4fd86890e3206fc4ac81de82c32e3c63189f5198e2834771408b891e129c244403d93ea01144fc89f7062e022c02289f7062e12c478389f913ea0dfc0b0803d1c6505864fc804513ee241c4fa87a713f61a244cf82d7062e12c478381eb13e61c644ac824b11a2078c0b181611495078e02280cb13f6256414986388117022c50d88f706da2b24267408b808a032c736853713f20c5c2588f0703d627cc48387190116) (ReplayFast.packedGroup 6 0xa8c67c80c7139e32344f8803d189a304c36f8901087633643df8c63134231946d085c7044e0a8c1408df902ce05a46848bf30e6e17f400d862d0e122dec6d282fd18022b6c2de84611e663b7479184bb1af62c3c4e083f903c1031e4c4865902c2031c061821282c3069c0cf89c5139e27c401e816716ee1c2417e8ac503222d0c3d684bb0f5e2c3c1f783f9037e0e52057c2c105020734483899d0eae31b4057891902c209f46e74161949205842b989070d2217044554161832605844ad80c31d7507e60eb89f083c32d1c0f041d7939e373c14081cd120e0584061808304e20a8c639863b137218f445d865d0e1e37220c9c76703ad05860b0827d1b9e27c20b0c90702c217f42fc89f1039a0a04271827113e6194c3848117054615cc17e82bf1372064c31e8b43149207e44ac86c682c305844e7820484fb0b0457781cd139e26740578b0f0c5228b20b0c1cd120e256c15182c113e20a040b082710c52031c109cb53038d0816160899d015e07340b081d78c52071e5878aee82c3241c4ad8e34815f104c206875680ff27d42fc85fd0036076c140827105422eac0c5810d031a1a544fe803d0bee071c46889f7062e01fc69580b71802006c0ed85f91466304c5bd8e5d08e239a438b8c8d007a3134661827d079a345450585fd050209c434a8bab031a062c0eb82131aca373c6bd80af02c2360a057c27d07860ec42fe801b03b617e414082710d2a04345d5818d0316075c10989fb09fe27dc18b82a1146602dc6e78b8f007a2dec64688bf18c608140488743046e08241188a15166212a4202848880ff27e41e4808f09a219b45278213007e388c0aa891f0a0e140c280875b190a2c54254807f057e21e44ac82d9054d01fe08b8e6f00fe295410e8bc9056214b40578133089e11dc1a042d985ca083213ec01b03b617e451980b7007a373c5c78c0108e239a46098c8d189a2dec72e8717198617f414082710d2a04345d5818d0316075c1098d651a5627ec4fb88bf1af609f40488c631d9e0cdc6c1820484fb00f414081db007e351c64e42058e6e00f42538d2b1802304c72e84711cd21c5c6268cc31aca3b6c6bd89c11a2e35443df8da11c8e37a436b89fb13ee17545828df91a8e324c669820512121e6a109c9fb09fe0a84140803d0792023c268850316321d0c1ce846f05c208242468437166210120ebc9f70bf217f400d81db050209c41508bab031604340c689fd007a373c51985f7038e233c45f891f03ae0f2404784d10d4e372416b81171cde295404f813f01da1d0c71341d78036076c2fc8a33016e00f46e78b8f094e30042388e69182635446468c4d0f7e2dec72e87171986368469588d1038e17dc0868ecf199634444fb83a31e46318c4fe891f133a1d6c6fc87370bfa0a0413882a313e61c2c2ea88cf117e359409783371ec6075c153821304fa22546bd8a131b061e1c68b862f15aa2e94484879b1e9509f608681f78e7e27f20ebc7e115e221f43c2412f93f2224434d40e98aa627f200dc9f501d2233c2fe85f3003627ec08689fd025e35dc72283c9050200fa097c01b13f617cc07488cf11a217f44fe8d77079217e42fb891f1b82348c14081cd12462f04711818d0316134200dc5f9025e2c5405b8c01191a373c38b803d03e63a2c5c78c4d182617dc72e8c6307f215bc767827d01d2345405b803d03e6129c62687591ac63af478f8d7b180211c45bd81f716ae2c446578b5b1e56304c08682810e2e17cc2ea88d10bfa006c00e89d30ff23c740eb8df91b8237a42c941d783ae27e213ec667026627da0ebc3c91421045e1408f5081d3075c08689f5079a23442fe85f90be617dc01e82810fde2f04150818d031603a42fc85fd13ea0a045e0818b031a1fbc15081cd0d2a00f40eb83cd061e0f2c297866d077a04c42578673091103a64fc8dc113f6125427f811701060a6c16c843708be03a208bc9fb039a2b2c16f874281d3117408b80e883af04344fe89f511a217f4209875703ae267428289f90822103c13e829b0d1613441408a170b5109f62fe8abe83af0fe44fd412f83ae04bc26a41d791a2043455b412f91a2043455b89fb04fa16d40eb812e84fb09f44fb47a1921e38aa3acc7b50bf2323213ec8d1021a2adc4fd875f08261d6405b803d050231342fc8c8d0f6a1e841e4808f04fa138418b8507119e22fc2588c891aa6063441d84d105ca21ac1c947a19a2a02dc60084711cd2304c6a8803d189a10ec2fc8c8d19b2359476b8d6313f23d0465f8b5b13e61bcc468810d156e37a44fd8df90ade208408688d10bf232346098ab71bd227ec05b8c011b9e318472e87a090432e3c6828ecf1d7a3ce479185928f6b27cc3798c0108e239a46098cc31cb91e862b78df91a2a02dc60084711cd2304c6a8803d087633646b28ed713f23d0465f8b5b1af61cdc6de8d2b0b261e7650581e28b2735ec39b85928f3727e46b287371de902de4f880b7063f2f0c4fa40b793e2032c4fb8777021a27f44e780b7063e04344fe89f11c8a0a2c01d879b0792039a3cdc10d056e27f44e780b70ed727e418e899d0386164448f88810eb50c7e18f89f9063a070c3b5878b82b61cb46e047779b9a27ea3b5c10d0d1f22ac4fe431f93ea04d426889f513ee02dc2e380cd13e20a363478b530962293205bc0b713f204344fe828d0e5e)) (q (ReplayFast.packedGroup 6 0x367c78182e705bd19764fd82a913e919666268edd0e1a3c7a093c4571bea049c1a646559a2a1c0a329cde913f6367c720842d05bd18e66268cc30f390a460b488431b5a0a4455d462f8e6e33c2316ced71c8d185e6bd85268c0335044098d4110221a622e2c7371c8d16f616f85b594063cd22d8cb4713c214122a5cd83107d14b676e8ee88a4f3c9c79687371dbd143e05b8da48a0b37a44fd8df90ade0562272cd671af63ca2270c9f518c63b32267c1cd07de12ee547801f027e1b92011c08f046602b40118abb0dc912be65c8de11ac10a3e01e8066851318a41478288891b30042388e6913e61bcc6098e5d1daa329223dc9f905ba0bac78c4155965e05520acc86d02b10556436815482b33d1c16f41559e920b7a033c067072505260ac814902a90d6e0e6803d0401030e06189f085bf0d6c16f8f2e88ef2aa465489fc8327064c4f84119823227c2237c0cb1eb50abe0e682ae817f02fc4f84399873227da230c0cb1ec1117e01e84e088bb006c0cd4459807a03b221bc03d167d0e8e1d189f687df00f474543e7807a384a1d8c03d1c090eb601e8bae875700f462683311c7d0e9e62686d086bf10ec3df835e8327064c229439d8d06253c728439598020ca21adc35b1a150dfe5648baa86b7139c00d892a809301244fe43418036114219ac01b074d0cce00d80448173006c05c42df80363cc216cc01b1e6d0aa600d858684fb2e9c4fe425b803639da109ce4513f908163b289fc8083006c0204203803627420fcc1bf13f9078600d8c7083af31444fe41cf994e27f20e3cbe513f9070649489fc833f153c4fe414d8036136a0a3c91713f9050e39789fc828324644fe4113939627f2088c9c513f903d639689fc81bb006c29340c38502020c06180e6818f35ec39b8cc48037006c4fa4067815a019a00dc40d0a2227dc086803d03a6006c4fc8e8306ea1ccc4f88ac91b960a045d782af011704fc483865313e617145f28bb9039e0aec4fd89590e961c644b6897f13021d8c5258ae90b82339c0ee895b0c0100f601e89f0809327ec4ac854a803727dc00d8145081a264c20680c712b2012400d814509623c1c7278e7d01ba06744ce808b13e6209c3a7408b8a2627d41b185908093006c0a284b1081a031c4ac808b1c9e241c4f980dd033a26740ec816702d20b04377857301ea0b0400d8145081a1e0c48389f301ba076415187bb13ea1444115804903b227cc15189f50a2208ac3dd82c101ba053420680c712b2267400d814512fe27c414080af0e661c7474885b1056218a417280471a6101264f882810b5202bc5cd87330e3a3a442d882b1066a011c02480e481eb1e1c4f88157050211646a2895b0c7a19f42fe88b70cae292438787e11449022e0cf80dd033a0534258801b028a07642068e7d1e0e1e0c045849b13e20a0401e80bd17ba03d4258801b028a0bb451040f59c4a020c387811102263b1c0e08141017a139426580f51cdd05060568e8119e603b408784c702820bac0a38143075a0eac206838d07ce143c1548e7e83830ccc391419f81ba067c0ec8638833f130c04d4161920e3c2206ecd15021a103400d8be7182627c406e8c4d1e861b7c0a28bfd180211c4734843b197e12c40a681bf101e203415382b91c4a0bb43998f071c9e39f469589f30502031c3f488e30e6e379c4ac8da503b21c5c6bd89f50baa2d041b187411aca19545ad8c7d1b7a39745978ed502c2384c67c86991a0627045a38c631602291c5058cc71b062c9c6cf8f3506fe382c12d4161827e1d944218a631d510536063801b028a04340ec84ef0f4e1e0c4f880dd085e3914082c28103f5031e206801b021a27ec4f8803d0502051427784b103b2374473e8f0717ca27d42888e8d0e66027e20d811715ce020c67987430846081c22a401b813e006c034c9f3030a3b4a00dc10d0036241c47188d88037027c483810d13ee006c77d8418803704344fb8069003626046674069821a25dc667401b821a333c4838889013e0c2425889f10502076432982fd007a10344b688bb1aa61e9c4fd81c100d219f41fe89f517d62d5415a8157003501a64fd85f70be617f45248ab90fc204fc54f8c7f144a080c576870f00d2217204fc907021a27c414081d9081a238c667861711b217f42d4862d0e120bf40c5818d13ee067c0868ccf03b227c4140890711c62364316847b1a2a185c646803d189a38fc19885b5087633642fe87090eb2358c3df8da11802304c72e89f3031a062c17e85a912ee26044b68b171b4a10344fb8d2b062a1d3450580831af61cdc1cc80c70ade13bc3a18cf3027e04146b28ed713822d1c56a809f099a05344ac8de9160237e46498f3506fe382c5008b271b060d6c0f18161171d067e25880c71aa6067c0e0c51113e9067e27781d9021a27c447188d90b6a27cc6678977130225b458b803d050227fc39984c71c4a020c6798743027e05320c9c03d03233a2c33341619b9e31820a6c88911c6275c42189f5056a081c1fe8a490fe22efa04fc1d91d02027c6a44105898e0704383809f820a143c04f40c7920e043466781d913e2238c46c82810c5a06340c58b17099e0532057c2711612062c20d401b8ae607e400d81cd05821d9c314840d038d006e0e686ff0ae60b040b285d513e20a0405789cf1d0a373c5c781d70b8e1d9c11382350c52) (ReplayFast.packedGroup 6 0x8d470e801e805b27c44fb80bf010a27d4048802d13f6096c19a8519062e00f40478281039a02b4115850704be10da042c12b13e61ac44fa80b713e2096c042812b13e602440e680bf0bf200f404782811ca600b44fd8907066a0f2438c8b59007e046c5958ce7055e248a05bc9f1058e04ac4f9825b010a17e4048828113ee394c05f802d13f60cd427580b707922c5425880fb12b239240ab8b590e9e1cac075c65702c20ad2074cd7b0c2e14b40aa408593ea27c405f89f7066a0c5c14087b10ae20634042404f9db6013a05fc12b13e602fc3dd825b13f227dc01689fb0122129c15484770bfe2c84275841313ea0a643f485910e320abc21b82b915920bb4754839d18d102fe4f8825b13f227dc01689fb0122129c15484770bfe2c8425884eb162a104c4fa829913ba164444b887b13ce2e4409385dd05da0ae46e589f0814b243440282de8123050c07a83ad028603d42ee827d13ee12c44f8814301ea177401689fb025627cc04880a5028e1c643ed890713ee0c5c2fc825b13f22bdc0e08a590fbe084c14089f503b603a44f987bb00b603ac07c80be81d727c44fd895913e61ac431d81cb1106284c22e8787027e081410d8aa481d30d0c1a283e9076a0ecc147850115be0d6455d4091816e0cd2027cde713f635ec0868b4705be324c25788710b7900b64fb804f005a241c659402d805a27dc25883f9092e1222016c9f513e2073c140804f005a35942b78df901d637a401e8c4d0256304c36f8c0108e227cc3798e3708763d0c0e689f71a5602441598d7b0e6e39741d38c451ce61e9c6de8d1518fa340c2c98cc714161232048c9f10962013c471802d07f217e409589f30d6200f412d8c9d1b8602440448507155e196c1588555112a1f7416289330aba03a2016c25b161627c401e81cd011e0a040e783c90a0600b458c41cf9a8e27da075c9f707f2013c2fc803d04b612c459080bb93e20a042868489085e10ac10981fa809f0cd44f889f9079202ec4f8828113f20f24281808f05c230b402740bb957a20dc0e789f1076e0ee4140803d079213fc281808f03fe327c268818d0b8627dc25b84a9009e03ac05d839e809f00f401f80eb009e073e0e789f6809f02b402741cf862e09942c0412b93e20cd47b540fb93e2096c58780fb0826129c08a8507039e0e4409580fd089d1a664f8825b1b9d1a5676e80dc8037006c0244667803614da2c9c01b0b25142600d85088b47006c2d141218036048232ec01b0f2d17c600d85b39eca27f2275c01b156d139600d81f684fb006c13e42138036084a102c01b0409129e00d8ace88ef006c636445d803611da21bc01b1c050eb600d868e871f006c0fc43418036075a0e7c01b039d0cd600d81c68383006c0e0432980360b6626489fc855f006c70a40e9803603a20cfc01b033d051e00d81468287006c0a142a98036050214cc01b16950a5e00d81128523006c088425b803636120f6c01b0eb5045600d875681eb03d400dc01b13f2045200dc9f703da006c10acd8b13e5080e5058c7d1af6199c08641ed803627cc4f881e183b207b20a6cb5b1ac6185a086cd7b06c1037679184e481731cec1c08a0e803727dc05c89f10502076432e82d904e209b40c681e113f21fa420684b1003627d41548511040e0534063c455161e141c1ce86291a1e164200dc0b9003627c414080dd03b20b64136818d03c227e439b8d65191a3454086803d189a30042388331162232bc2948e69087633645ad8d7b1b7a37e432e87e911c6369463b80c70172006c4f8828101ba076416c870b04da06340f089f90e6e35946468d15021a00f46268c0108e20cc45888caf0a5210ec66c8b5b081a35ec6de8df90cba1fa447189591b4a373c1548511171e379c0a68395165e141c3a08ed70b222894148862f0a262d1c1a040c798c226846328ed70caa18bc5a38ad50406141c21b80890d32331c06342038cba27e43f4810d11c61cdc6b289f10502076401e8da5144a1d0c6f3833483c302e44f8825a81bb02e416c8710803727dc1848a990172006c4f88041831a004400781d91771006e4f889f5081a37e432e83ad13f2043447187371aca02e4140803d189a3004238833112b207646468da51b9e0abc28882a9171e129c194814d0f7e36842838741025e24b4509804105b21c2c6d680dd057235ec1c78dbd0b6627540f085731a563b6c3178aa7003617c20f0c65d0fd204343c386e3042a36fc14b82990405037629e82a103b21a5406e851105020abc0f084eb13ee0c2425881171d56037c1a881570d6a1e1a020c0b90082158a1d6c0b904b70a041d681d900821174040c08104d902e608680b902f603bc08ac25b13e903be4fc8f01158102e64fa825b0cba1b443bc878912b22ec408680b9120e1dfc4f882811ca607644e689c9153600f44fc844d11c6181456085910cc6141c04885bf03f602b46d6813f058e2a142a885790ada2054077811b0ee502e636887890ef227c41408e5303b204344e689c90cba00f44fa8bf90ae206344ac80b9176227e422688e30c0a16443318507012207ec09f8a850aa21bc43768bf50af215b474780ef102a0452368c10d16150d867748a0513810a26047836106ca338415982888a9732d4199cf1d0a95031e0868da5018e0cca34dc17b1771199e6268cc314160e8c575852c85bf))))) (q (q (q (ReplayFast.packedGroup 6 0x7340098a3313e5004e4fb89f513e200b4140803d039a19b4047804f00f611bc01083c9002627c44fa8021079200b4237803d011e0734140850308be1d0c58c8271175608240c6869d09a202da009c9fb1b9e09c418b86fd1756004c03f829505420bf40c689071722238446e8e4912b21d3c26888eb1d26052403385070a02281c166803f19ce197c32b819f0ba500fe4fa89f113f62564016804f1b9e1c64470846f039a0a0413882a3055e07b43c0819f0ea2197c0b08a2f131100864f889f51b4a00b4646803d08de3134047804f0502138c77f8907199e138427b89f113ea00b403d846f009e297c05a8d15191a00f40e683ab087633646b38ed70baa31346318831195e0a041388155029a358c047852f007e138c60982a1052a2d6c6bd87170176379c6fc80a513ea35ec0e6803d07620664171802101cd029660088b30b46029408c40e7938203ea05dc9f113ea02d4016803d011e0a0401f81cd04e20fbc60d874304b2109c1058132816b27c44fa81cd050200f404789fb0a06351c58c407b93e227d46bd802d007a17546268c631062023c02782810e2e32341ed835708de0eac21d8cd9188a01ec6d284e318263bfc483874b199e1e3c2708acd0bee00fc30c8d671066368460088b31e66185c681841913e227d40e68281007a0abc01182e313822d1c56a80b51ce22c9a03dc9f113ea0c1c016846f07b600f4047804f039a0a041388bab002601fc05d818d120e2e4446e84a9091e134408e8833091227ec01f80e700ce104c19c85070dca133c011839b03da2aec15880fd00f62c54103844e809f013c57740bb93e227d4140803d039a19b40658bab079609c40c68c8507c6004c1de40b59e9a0b7a027c9f1028a02d405d804f01ea27d44f8802d028a35ec05a8d1508de02ec02780f90e6e0fbc6958c8d007a31340e683ab1b9e2e3c14084e30876336463e835f04e227dc0938d650c0236f4681862f02b2282c1ca850f0b6105666f4862f0dae359439b8d7b198e360c68b850481eb084c07a412793ea27c46f4802d1b9e2e3c1508c131af634ac01e8c4d039a0a0438b8c8d011e140c3368c3f06b630041ca85271a0a282c63186591d9e3ba465a86d715ae141207cc9f113ea34ac646803d189a07341d58dcf171e0a042718c13120210ec66c8c7d06be09c415089f70e2e27e46b3808f0a0619b427e8525187e0d6c3a18c01072a149c68182091a0a282c6318ecf0c723ba465a8d83121a3cec56a80f50ca620fc4028da51ede0b8c34e81271e2103d64f889f5039a0a0401e825901ea1222027c9f113ea34ac68a802d191a00f462681cd08de0eac140843b19b231f41af82711af617544fd8de70426013c4fa89f1005a27ec1098dcf120e0734140846f09c627cc55a87e901f21bf45d588cf05fa25641c786a70bba20e43a785c119ce2dd453286570a5e1672027c9f91ace055429380a502b2323c4f889f51bce323401e8c4d039a11bc1d58dcf171e0a042718c13120210ec66c8d2b13ee37e463184e10126282c287866f165e013a0acc9f113ea323401e8c4d039a11bc1d58dcf171e0a042718c13120210ec66c8c7d1ace09c44fc81551a060a8414a8cb5121a37e42708a0b1e723ba479d8d830dae0b7c0ac8f15100902964fa89f11a56323401e8c4d039a0eac6e78b8f0502138c60989010876336463e827102aa340c1af852713e627dc2ea87170a021afc0fd828718021c2c09f849918c61a9c68288430c723be43a78ecf0bb2360c36b8cb51a2e02920aac9f113ea0a0401e8115839a19b415082950512140459640bb93e227d469580b51a2a00b4646803d189a073423783ab1b9e2e3c14084e31826240421d8cd918fa0d7c13882a1052a35ec4fb811513e227d4016803d039a11bc140827105420a544fb8145025627c44fa8737005a0fbc69580b51a2a323401e8c4d039a11bc1d58dcf171e0a04271843b19b231f41af827105420a546bd89f7028a37e42b783f91e22122405d8735092e37a46b28601072a36f46818a0b198e164a095c9f90e6a0fe478841159bce045439b8df918c61384505839901f21bf41e483c3079e30046b284691a0a12f40f18592822b27d44f8802d191a00f462681cd08de0eac6e78b8f0502138c60989010876336463e827105420a544fc8d670e6a0f541ee83c906ca36942938d03165e13845058ee9168e11a46fc815881f320341c78c16816b27c44fa8d7b1a5627dc016803d189a07341408c8d1b9e2e3c4838e9f066202d41e683e107ae0f6c5cd8da513f235942fe85a90e6e138c14a82a11cca0d7c21d8dbd19b203e44e08edb09c103e65a389e108d203e205ac0b513e227dc3d3821313f502d609589f513e227dc01687a713f605140e68281101e203440f882508de09c408a89f108260aa42448c17067a02d208ac1150a0e0a6422c89f513f227dc11982350c52082c1038937179211ec58783b30a0e0ca40a3c20d182d04564f889f5007a0734140863513ca04543b0813f038a0f9c0a1ca2b180618a41038db2825727dc3d389fb13e2010c140846f0426039a093c59b0809046e3538dc881f737e45a38cd70cb903e66fc87a71bce056204bc4b1012e103c24440f593e20a0401e80bf885e10ac0fd40b7880a0a6c3a682d481230fe44dd401393e2004c00b81d506fd02164f8801f811e) (q (ReplayFast.packedGroup 6 0x28ea04bc0bb173e2e3c17c80bb06320dac5cf82f7169e2d7c5b880bb06d605c45cf82f717422e1c5c48b7916da2d7404b8b4c817705e41b5831902e22e2c5c68b7901262dc45af8b51012f2cf459a8a29166d024e5bc8b63146a2d92005c9d9001502164b2800a80071f3c001407f8f9a000a003c6a9000d01ee350800680f3162c0034001800614ec0004077800614d40004009857a0022002c15d000901d6096800080e704a4000407180f20002037c077000101b603a800080d701cc000406580e20012031c06f000901860368004807b01ac002402d80ca0012015c063000900a60308004804f00ac000402580520002010c0270001006e0128000802727dc03d841913ee01ec3d389f113ea00b41408bcf13e6004c4fc88e300360afc00a8299025e1fa438c821300f627dc1c782a70042103c07a838d05da12c419d833d08a603941ce8656803727c44fa801313f2238c1a084e50fd20a64016866712b200f41408bcf13e61c64109807b13ee073405780bb05720abc3d384b1099e006c027ca9f0a9a2aec42e82c1040e082c6da401393ea27c403d83db01262564016803d00261a641408bcf13e61c641098d2b191a313460986df171e10ec66c83951a2227dc1ab835f039a241c07c8df90f4e379c02780af083602ec14a82a10e161a9c15c874f055e025c1ec80c30086021408d8ccb0a82195c08c80e91b4a01fc568869c818727c4027807b01f202ec1ed80c2810b27c44fa81cd050200f416387e500460214158409793e201ec1ed833d0185013e4fa89f100f6004c4fb802d0f4e379c6fc803d0d32241c6958c8d189a0a045e78c130dbe2e3c21d8cd901260e546888c011a0a0d5c184835f0e2e005420782ed05ae387c04b8ea91b4a35ec30b833d165e3b3c1d18ccb021a03a45a38e091406013c16f846d095e17f41c18d66823727c44fa802d007a004c34c8b8f05022f3c6098093180234146268717191a3b3a07cc9f700f603ae18480f8812727dc753807b93ea27c401689f7039a01ec18a8093014b04d434d409393e227d40498de7002627dc03d83171b4a00b4646803d189a0a045e78c130dbe1a645c7843b19b234ac68a8c7d039a0c5405780a502aa0d7c1ca8a0b0d2a2cbc76e8c011a0a1c5c6bd810d168e0b7c2a58ece812727c44fa802d0502004c0e689f700f60c5405780a502aa00f404783171b4a29b46468c4d179e304c36f8699171e240421d8cd91a56345463e835f0baa1c5c60d8c3f0e86318c2708c01012635ec30b82070416282c6828c8f040632d45a3833315aa107c32940a593ea27c44fc88e31aca00b41408013039a27dc03d8315062e36940a28d15007a31345e78c130dbe1a645c78c8d06be34ac21d8cd90e2e241c39b846111b239b408b85f318020e5404185f11a0a124c316874307de08cc51381f51d9e32d46fc850880f727c44fa89f700f627ec08d89f513e200b401e80130d32241c03d89fb1bce32346268281179e304c36f8b8f120210ec66c8d2b1a2a31f41af81cd0e2e03ec0528c01072a341450580eb04e216a40658da518c61d2432c820301ba2d1c0278df90cb9046e4fc866711c60a643f4812f0be2256415c85f301ea02ec07ec6e105da103c2ce839d1d5103ae4fa89f100f627ec07d80a512b200b40098699120e0a045e789f3039a0a8c07e8da5019601fc46688bd1c921c2c420874f048639342b980eb16b103f64f889f5005a323401e8c4d0502004c5e78c130dbe1a645c7843b19b234ac68a835f02aa01ec6f380fb014a0e5407e89f113ea00b4646803d189a0a040098bcf18261b7c34c8b8f087633646958d1518fa0d7c0aa861700f6379c6bd89fb01f602941ca8a0b0a5a1b5c5a382df05420a541518907042627dc4f98291052e07347038e091406119405c846d0e6a17f446588bb095e046c6b340fd9bf2048207dc9f701f3062c2bd40f593e227d401680130d32039e1408bcf0df227ca05dc9f513e200b405ac41b022d02964fa89f1005a019e0e6806680f701ec048c09113ed01ee4fa89f113ee004c258807b1a2a34ac016803d0d322e3c1408bcf189a323424b83951416304c1f786df0876336463e87bf039a02d44f889f513ee12c403d8a73005a323401e8c4d05022f3c60986df087633646958d1518fa0d7c0e680a51836108c09380b7815e3bca052c9f513e227dc00984b100f637a453985810ade3454695802d007a1a645c78281179e31346468497072a282c60986df0876336463e835f039a35946a785c5014a27c44fa802d007a004c34c8b8f05022f3c6268c8d092e0e5469589f718261b7c21d8cd91a2a31f46b28d4f1416300468283ef0e2e08cc5138cc71e1a02dc3d08cb51d9d02de4f889f5005a00f4626828100262f3c60986df0d322e3c646835f1aca125c1ca8d2b13ee10ec66c8d1518fa353c2e28a0b07de08cc5138cc71e1a12c403d8de90dae1412052c74301062b2417680a5198e37e42c940b593f2359c30a8d4f144e35ec0a6836101f2032c6d285b0814b27d44fb84b10566064a03dc0f513e1019e285869a809f27c44fa802d00261a641408bcf13e60a4414b803f839a381c704838101721cec235858505460b04586402193ea27c401685fd14920afc08b401393e2004c4fc804f004201fc4838b908043004c4fc804f199d004e4f889f5005a) (ReplayFast.packedGroup 6 0x6c09342cb882e105414d41b5836a06e415842c59bd637ea111cddf1b76088a15ecd951b4d0a3e1548d2e84df0a3c633425184de310a018c031183d09360188c18847308ac1288da8845708ac1268d96845708a411c8d80845308a41158d6c84530abc1148d5a855f22bc3e182a98d4a11e423e82998fee0a5e3fa82918fe60a3e3f687d904df119c096c43d006309f4180400f801e003415b8055025a00c20f6c8f1059607b20edc59f05721c842e081da80430aec48c872d0041028e28d80a283c7078c137428983c610a213ec1e30d9d09e62ab84f48127024c61d4275812630e2137cb930815078e40c81e316d5099673384c084bf399c73540c18182308a110c0c11841024e0608093184907be1108c088183097c37a847508c603040f78bd284bf0884606425b8442302a128cd93049b35f411ccd690457355c114cd430f89030e57d80c2844b2be4061422384461b4c6e342238b2a374a110c44308e6030422240c387e21a7c06187b8843f246433f871f0ce900de449888f006e144a04ec2b9013a19aa08dc6ef023501fe15c85db00fd009e2f28026843b0c244fb421b93fa267c48b8986842f12dc17983e90a5502862e380a0841b0b1c18141f585e2276a0e5c6f112a61b1a060c43101822eb40d8cba30ca22e92060c1b103962e3c10681cb171e06c406081f517022d9c1f8869f01860f4c1bd86db07822be450f8afa841b2de45bf82f903e9080e2b5820c834b0a8c2bb81a50dd1073e45388ad1411072e1018b968363080c5cc40c381862ce20b8c15308a90466208871481e706c44f9409782f609fc1394093842e1c0417d832503de2f541b481cf0232025c0b8831906d62ed45d18bb716c6024c0798b65174a2cdc301411983962db408c80bb1705073e08c80bb039e2e1c5ce8097176d085e6088c0f06461bdc0f7c439042e080c5ce81ef039e2e2210bcbb30dce080e0f78b851706024c0fac1e316d107be0f181cb16dd078e1f986dd05fe030c59d41cf8812072e1fa86ab01860f920d7c80f11da158441d413391da15ac10b411b8aca1b2a03fc5a10b2d00f631f81cb0073192c15a40378df6282201ac2a502e609ba013c5a10c41009640688d4803729140d7400380c2009c00d815d004a009c00189fd04f100ce20684b308fd000e00189f480431adc2e44003804a009c099802113ee009401a8193007a00e4013855100061a0c2c089fa800700e401a803d00420094019819303c6006c00181cf122200dc03082c1003a009c10181e3039e24444fb803d07d20f8c01a80250042006c01c8003006e007403082c1004e01fc0c98551012a27dc476816103de1b1437686f103ea081444689b71366046a0fac2b50392169c2d2888b13f20bbc109813f039a0d2414a826d095a0a0c50384fb03e9080e47685e102c2188c46b81dd0c9a193c4e282b5040a2234445854f0c621bc40f786c483eb08dc0fe41ed908e07b208dc5830b0212c44fd847f0fca046c41c893d108e265c50441ef82c227dc0c98aa30b0212c42be89fb08fe0bbc22584490236222c44681c90426073415a8229052a160c3f28239101624f44248847132e153c32687ca83c700840128033032600e40f141cf93ee00840128033006a064c01e8039006e0b0401386b103ea24440e783eb03de01ec4b084b1090507be09987bb0bbe16fc15a86b103261b1437686f111da08340b082050c9e22340f7854e83eb00cc01c814883df0bc44e389db12ce1e320c9c7990f5616e40c941cf91da073a0d9c1c903ba191a0d6c67d054d00f64fb89f3007a009400d81ad148a06ca0f6c64f1229000e03080270036000c0ae41c18c0e183c2bf81ee800724440018027004a04ca083c5e10c45000e01c803503ea00cc0f682b70582008401280370382000c08387bb00fd041e2e38107040607bc2a8807b0cee1a0434286830d6227d44fd8213039a08240fe850313f2168415387dd042f203441d40038b8e041c10181610006222a03fc7c70425000e2e38203040a0ad40ee85a50b4e16644fc820d04261f1c0f78551042e0a9c03f80031075085e09f867d13ea27ec0e682090a0607f2109c26f14ae09aa106c7990bbe188a102c221044620e2101c6090c22080c2bf41ef8c0e183c320407b8d8a01ec361416183de0582101c6090c2219020fac03d004a006c0fa416182c20ad20fac9f313ee06b425c81af043a27d20f6c0330072009401081ed029223b40cc87ab04da085c4fa41ed829209bc3d581e391da06620edc5db0b2d001e003821f0d8105860b082511071075627984d8839f17b44e788d682c307bc0b041c18066025401c8025004223b40a481990f5609b428641b393e612e40d741ad93e612e409341a98bce18820cfc1b313e506663108a950c3d064e3d5853882f3154433d8681054e0ad440687d7107504ce4b0813314ea12020b0c24d056905263cc8148826725644b0813313f505764fb815d14ce0d1a0aec34b13ed0566152827482ab1f7441d414991da17b4310413387f21212096c30b060a0a6a094c9f302a612cc0744127835a27ca090c9f50a220274112411d94ba1cf208dc407123627ea08cc097176902864f680a080bb27b402e40f98bf2273c3c640f5909a214450440e9835227ca072c6c915021b1a061cb35166e02562d6809513f102ee5d28ba316f2))) (q (q (ReplayFast.packedGroup 6 0x178457488d90606203c28a85cb069502a62b589f911c602542d085ab0b4e269405489a513f2238c4ce843112b21fa405e80e5035e06b2054c1b312d225c44b68995133225cc430810f17ee04fc21980a909322fd40d28a12836727e42d580950ad6238c0d989f90b5602542b588e31126224405e80a9027e03940e586cb00161e8c30385210e26272c1f341b38b9a1f8c05e80a9027e03945ff41a5840a2232087c2a70bd60ce2054c43303f61264161405393ee03840bd85d0804327dc07080f717e2008417e85d080430dcc5f489f3004227e447384d5133a10c405e80a900a6016c4fb84cd0996134c06f80e101ee0e1c3c1815709421e1c07282a30d0604fc03f811b0f561e6413881fb0bfa025401c83d280ff01fc4fc40bd8dd627e437781bb142502a64fb841906e627e407b84cd09a613c447385ab0eea225426e89f717d227cc07087830ba2128424f82fd14261a24072402197d227cc07089f70f06127c2e882fd06e627e43d389fb133a03dc26680df070e055c15f8021043e241c52482f1002e004428e874a804327dc029805b0f4e03dc06f84cd070e055c0708783094212c422b85d105fa0e444fd8be90996134c00b80110a3a0dcc15f80a9004217fc4e789f913f626744f989070f760d1c14088d70dda1bbc378810f012a06cc433832b03f502a64fb80530f4e03dc06f84cd070e055c0708783094212c422b85d105fa0e441b989f913f626740548be913e6132c2698281017a241c222890713f227ec4ce805b0546069437686ef0de2043c04a81e303f60ad453182e0888b14f4227897712fe11144448af30fd21d82227c017002214747ad42f1930225dc4bf8a3911120bc4153432b94c62bf2170c13f05c1043e4fc8513120e267428a877b11ca237c3f3854f11120ad205ec28113ee288405e834f09860cb4195810f011203c21c8c37313f227ec4ce8683129e1fa43ae405393ee133406f80f700a602a61c384b101510b0e3d586c480a727dc06f80e100a6130c2be407f87221452029c9f70832038406f8017002214741b989f909a6132c5f489f30bc203dc4fb8bf100fe113c359899d058611642af843114262b143d58053027e03944ae8782886327e44488430888b11144fa445993e60b0c26682f18d121acc3c187a709621284178824f08ae298c509855b0d8d113e4fb897f09620d0c48883e680ff03dc5f489f3099a0dcc4fc80df057e11545f7807f054e1abc227445593020fa203fc5c100fd113e1538bea87d3005c00885e107d1111611a8089167d110e4f9829d030a04a221ec4291502049a208cca30f563282060c41117b2030461a42df8bd20b7a0ddc5a70a29069e0d382b4836f06ec0db8a068873177c3c6443787c62eea218c7e7063110a62d386490c4d023604682b0884f09b451b827283bb188c0ee8620874f141c4ce83a6882f2e3c05dc74701750cce199886886cf0d9c434441586ce2192110c221186910460608c3687070e0c3e042398446116c06189e304710e0e1c18ad286d336c41b443e98a3a0fa21a4c16706910bc624a82f082e314440b842cd88220b32205c25b1189102647385e111ad101e6d7836887eb032c07843f3819e034c14d43f18fd20bfa1f7c33310c90fa626389f9120e0f9e47388d687cb36641f1cad31b560e0a1e9c6251502189a0fac9a903e90af615e82228783209c68a439593e606141ca43b78bde2d9405d8b8f036202f45bc827c876315ac3d586c2868315ac1a043ad91b62a5c46943ab86de13cc26f43a793fa14440e984da8673238c19c8025054d0e763d2839b91da15ac3114395897203a21c8c5a705690b360c082cc871f0aac07441498ad6052201cc64900710c8e4fc89a306450c664fc83190ef50cce1998862844729e4199822287070ccc3fd425b93c6096a154c9e308b6030c1548d34852f278c0618297192d08864f1822083df278c0f740318186278c01840c193c60302114c0c308b6278c1148d7e851f030c4f1845b051d09be4f180c304dd0a464f180c305210abe06189e308b60abc6ac424d8186278c126429993c6030c14c437b8186278c14b8c9084a3278c0618250825b278c061812c84fb278c061827c8177278c06180ba86d7013441642798f6e09e21b4c3330f910d9e19987d086bf23ec0fa435b82a608b21a5c9f9054e1f7432d434982d215cc01e411b823615943778ac2868f27cc3dd8786868b157c1a0c7a50d850cee06189e3025a175c1288a9c8673203c47188d4866b27cc14e827582a603ca049c0cb0a5101364f18275066a304c53d804d01250cd61108092866736e46db88fc809b07bc0604003809a000c3b44035817a00d2198c64b0ace0c0c194ca890c450c96326864f14110c8e4fc87eb0b56196a18cca8b0b990a263d2856b033108960c282a50425060e4f9805713e612fc0a9818301d1078e0ee81c90c7902ee0f180bb0511030e112856d018500de01b877314110a166b38d6e806b0a1401a41ab8ace20f40d181ab1512189a185c59f0ea90c0e2b3864b0c4d0c0632485bb0c810bfe2b5895910750bee47a856b05f316ac3d2862085ef1e6435d41a38356068c31142f38c92169431242f193f61a244ae876285df069c36042e18fce1d7216fc56106cd05de0bb829a85ab1ae435b82a6859b053c3b641278b4e1924312401b93e6) (ReplayFast.packedGroup 6 0xda20e4c68301c901d625489fc80e711c45a284d9039201cc03a84e0816303cc26680b089c30b344f944d9839227cc246c9bf13ed11c60e489f3081e2f9a0e4c3b911720ed40a289f7175207242d085a709d628c4176847083932ea426c89f701aa035c04a88c3077222e41da81450bfa27e427089fb13ee12c4246847f02f60bf45648e1f16920bb41a182e5069a016c2b5883903921d3c332447185ca27dc0a284b108fe12241a6817b064e15ac23885dc89d7035c0a284e589623892270c9f901b205141898b4513d2327c12a858088e3354c1a685cb08e113664fb859f0b562ea426c8145057e2d140c585ce89b3203c1dc82a7134a0aec5a289f9028a138433d8313169212c44fd82e5091a1362270c9fd0cf605143c18bfd09320d0226cc91f1729072632481c90c850f1e3d5879904e107b644c890303d90b2634686790591074604381d103f50efe3d58bce836f0f1c1df81b6852f144414b44d794261b1a269c67b0681133e14f89eb04d51336079802d01d112063cc86b10235057e17e848080ef1e94227401182be01dc0ad8010866323b4198434393ee12c41768342818708a415e80c31be1132e0ee8a12815b0254056401b93e605d425c801a85871c4c16144ab8b56239c31240b38472096c05944838ad6256436641b593e603cc58781b4837327f427783fb09ad01462558482804f23d4013401b8372014400d44c5989a27d463185d50451117e62689f518c6175422f44c18bba038205ec5a1017912f63dd82f6896f15ac36244af80f60ad2192c943064912a62a9875683eb255c0fa435d8cfa177217ac2d50951091e66a8a7106ba0bd412382ae895b280c2108aa68917081444541a78486069a21cc8f507e10ab63cc8438846318a408f82308493061424541819aa61b12094c1810536015c094421787c6357a0c4c517055a085a0c0c189030109161248245056112a633e86c2894f177417f44a58d0600e203cc83900f21b1a091c1230c51128e4fa851102a61a8a1adc9f50a220d6a250cc551626116a24fc673098912364ae84888303060414d41af990206ba242c5670c96188a231c7ab0c450c663f4884480ff0c6403f43ab93ee34ac1ab846286331f8c18c426584fe27a421341e391ea078a12fc25f04c90a5e0e983aa8397318c0e5416782ce0a5a23ecd9906d111e66cd836888ef05ec67742c98592270a23ac80d0aa511ce2d3889510ed11c63328838870f168432d41d5870e29dc0ea4467860e2cca162c0bb116107561b781d484f337bc6fe8e110ffa09e440382c5101111960b98aac86d737bc6fe8e110ffa09e412f8265058b16243e98e0b1c1a15bc6f382c48557345436c8cb0852331340f4c291055e32b41b5412183d227d41558120882f05ac0b2807e835b06b439341a5834a1c9a1a3c1ad109d0b4e0d2884e84bf0b4c12f422184423122060c0c1189106be64d81ae80431af401040c5892a0312137c34713f106ce13781b287cf24144858d70813b021c04e41f591f207d21b5c36b03650eb6351804b04590bc664082f0852f05a41f341cb852e072a01ec039075a00f2137c26f19d10d2666e81b2847b0d2415a423b98ee31e43b7823d04761ca201ac417047200d45bc44639a6633521a7cc99035d08361a7820c83ff07f451f81fe88bf2324157435d9a7e0d746a0445d9b060f9222dcc950395017602d805c85330a640d9410f821e03dc65e4459826e1db222bc29f01aa09aa22ac74313f5113e37586810d95111637785650d89104660989f3049a1042210c5130b4e198a1a3c5ab068d10463798c5e88130c0415a43e9886201fa1f3c039069215cc1d6ca910c890e4648388dc870f27f41b7896a84f709ec14a827286fb043c485437b91ce08ae2f089b08447241c20441bb9aaa1d1c3b881ba818735543a387710822088c22d80c313c608ac6d3433b8ee21d1c19d42a98ee21d1c20882a8852f1d1c3b8829680631d1c01842299aaa1d1c3b884110451043e3a38771021d09be3a3877104dd0a463a38771052109363a3824c85331d1c3b8829886d71d1c3b8837a84a31d1c3b88250825b1d1c096434b8ee20daa026c771009a312a1a3c8f512c50ce601c862a81ef1dc46aa87471a5603da195c67f17290c0e3a6858085e323cc0e542e185921eec3c642df93fa0dbc2c742c38a3e17320bec29f07e609c20bbc17d02ed0abe47f81b2851f1264241427d8e8e2e3c0d8812c84731d1c11c413b827607f211cc1b104f9087e0e58c5c816302c415841e393f216ac61741cb8822128a0ddc411047106ce20886d4835f104425241ad8822212a0d2c41106f9043e208828e81ef104415740e18bc223b446e40df87f2125c242407180de01c435140c5893215ac12140bd91ea15ac31040a9862e12e42e1405393fa273c3af40218aea0b7a00bc49f02f61202005c02106e627e400586688023241c603400b89960084269800b099a005c008851d06e627e406f80e101ee0afc04a898280430dcc26580c5063a27ec5fd8373002e004428e842100170afc07b80e101be031400b80110a3a0dcc26984cb099a2fa44f9802113ee014c054800b12da0fa2005c45500162ba44d2400b93f2238c26e80bd0eea224c447865b0ad6043c09f81cb01ca1b2c005881b0f46148450489cb0759043e18e856b13f2238c2198499120e)) (q (ReplayFast.packedGroup 6 0xd9c1f28cdf0ae221c42b788751bce342c1f1854a8a5f27d4379852e84f337e413c457b90be359c2bb855b1ade270466a82b31c5115b642d841508fa15b22bbcd7b10be360c6c4855a8aeb096c7344571880e0d9c2aac86f19be155212fcdfd04be38442a5456d9bf227ec6f4856f0aad159e6c18cfb08fa10542ab427990e209e2028c48f00a1157671b84a08423318c2658210873f37e46bd8edb1382101c1b38d6f1b0615741f28de719be15bc2b3420d873e08322aecd7b1bf2360c6c48407192621c41f1855c8acf21b42b343e39bf2383c7088e071c12280c6fe846d07c515a642f890d082a11e42ab455d9dde1572018c0bb14f600c22b3ceef1c1e15762ae8d0a8ac321c42aa454d90ea15322aec7fd1255156e1f784070aaf21b4649855590ea383c2a6cd0b0a971ff427343839b320e0a28dcb731c010136026882e82c7058c4f9430b8bce0c2a18dc51b13f102ae1fc80aa80070c6c001433b86760ab611c82ac837307640dc4031806230c22a4cbf319a914664e7851885df15a4177412193ea054c09042cb85962f6c14d4099813208ba21ac2e50869150e75982ae8a8329ac6eb43fb88da37821b7c3fb06dd14be676852e872b30741ca433598c60cd44fa453d93f626bc3f08a9e84ef0a7413382768a7727f4206889c86df0dbc2768b408a6b12643064335999a14d2126c34b182627cc5c78b790362093419a434993ea318c2ea834887c70f8c6f645398baa128229acc6b0a5f175410f452b989a13d2292c3ab055514862f0874a852f2dcc6ff82968a3f104c38a451b91ea2b72287c3171375142e53588568a13061405189f28a0b1bcc1628748827708cc09d4387870e27e2124c317097209220aac56b0e3217740aa82a68007063400144ff8bc223b446c444f91da08aa19cc9f911c617842b580730b561e9422787e306710cd63798ccc805b27cc0c28335005a110a11cc239186230cc52982c889ef11b41f144f599da13ae10f845b1d5d0f8e1f18de11b3105660f784a504b630045c78b79051605621cacc3114f602ea1c7c74914f60e3a152c9f3054a0e5216ac2b905a913861a78e72839f073c50944cb881610ea0cfc7a5033d130e1648748897f27d463185d518d606ba05dc0bb186230cc52982c48697129473441bd855a333437981bd180106961a581a4897b013420581a48063129401844af9a9a321a22dcc8308b508861108c58895b088462d40c181823162205c0c118b50136060804c86770cec463438f86762322156c33b18ad08e611c840a84b708e412d40bb8176102a058c0b113e5072e35b82ac816702cc0e5404b809627d2068c38f13f90276068809c8213016c15181090c7d000648c8000895319441fa43f78826264a0d2c82f07ee0692252c0bb04b5128e060804d1d2902761b8809c892b1264269404b93e60a740f28185009510ce362813f093210ca0eec56b03b906f60de89f282b717f42f6826a80b327cc02c84bf02b5053e4f982a5029e084a22fc5a502910ab639687bb05590ca61948626809727cc4fa84b300951156067809c883b0c3c54c439593e601641ca43ed853e12c41f68752882f0c245fe44118ae616320acc17302b10086407802087ef10ec1a743f389961b121dfc55301450cae20888c882e30b0c2528202824f27ec47a87e9024e12144c582b4829f27cc0a783f282070cac4fd404b93e605c42a1810300950e3e27783fb09b50b2611c88b082c7054c074415b93e6054c1c7400182b600040b1872d05910ede04a83f6820f00e408340ab861202aa01ac9fd164a27f420685491cbe379c72b8035009a05ec3798185182630040f78c1d1862316c4178e59076e334462b8725191a0d3c0d68da51af6385c7218c631a5607bc60e8c3113f21cdc6b28af508b62d8469b8853150616bc62788591b0e0fbc6ce840713560f8c6cc8d831ade29c422f826e86d72ebc4fc435f91ce16ac31542698f3e271c1af4267920e09a4133435b8b421772134c9cf083a09a42fd88ed13ee1cc42e7404b93ea054c266835b0946012c05840e981d227ca0a7c05913e6053c074c4bf01d10a1639b828486331a0c241425589860bac2ac41ab881e0fca0aac8f502a903ce4ac8689068102ae24a8a68800b02ac00280f2834f1adc269402591da15ac3c9839b029207742cf81a7101a009412181ab0f1212ba0d3c8ed0ad61e4c12a82d50d0219ec36285dd034d0b0e2b586c2852f21cc1b54289830a02a209ec13f027a15420cfc56b1479052e3a6893a806b030411081ef04b6304c01a8c0081e727cc0798a23033d024e0ec8092816302c40a582b084eb0f8c680426391ea15ac4ac831884ab0b54361425193e612cc13a42478bc2241c2c242218442309c06081ef14a107d616189f880ff27e447a807e825304a44f941e3881a0a5a059c2510165075612389f6821712b44fc40d78f320efa051c5df097902860ea89fc80e7078c4fc405f82da105a02ec7a903e9011e4f589bc805f12a406580d5117201cc2fe83d30c92035c06c83b9076a051457784e113e62ea423f848905fa097412a826302f612644fa89f7068628c417682e5069a0c9c017810b00ba0a242b5805f1072028c314866509d21d3c050804708a9138657781451752251a1b4c3691c5913663cc8e1a8953051406b8ac913ee2ea42e744719776) (ReplayFast.packedGroup 6 0x78c03b81e3064627da03bc7a50ad601dc340840102be02a44fb415f93e628642a880cd0932057a0e7c33b0f4a15ac340800700ee10042f089f7039d078e4fd831b03c501ce4fb807906de10a41d2839713962714177840113ea25b415582fd030a062c0c689f300e613b42638a1c855710042f081cf8c1a12641ce407381e623b44fc8073055616ac3f186f10dda073c557439d8f4a23b40ee856b03520044080833108210dbe03c839713ea0bbc1ce836f13f10e7646882fa85df01e421487a513ea0e5c1d2897f13f62ac40cf89590d121f944f989bd0bc623b41ce81dd05de0ad2214c29313ee113c0a28bfc864710044bc42f391da27ec0ed844f06620bcc0a285dd056a0a3c3f2810280ef0bf40c2807713e5001e4fd85f512b2001a155c56b0f4a100419184ef055510460bc89f2874b01e44fa85e105f6263a1cbc39713ed0e7e38d87950bbe076c170431b93f216ac18d41bb9ace17640dd4397872e01e417d85e0873723b41ff86490bba0ca433f8823103a2e521cbc52113f227d41cb836f13f50e5e03c835d86ba38e40cf435d93e635d20d4c59f035109d6487827486b735ec42f412383fe0e5c091839280f30d6c03c8292804f31345bc8026832f065c3b441bb9ade360c6c4847d06ce24341c181ba86331bac34186b10905063e3758318807b05a40c7803c849b06c45c78b7918aa00c4126435b80f20cee0bd833a85eb059c17a4347920e0c0219dc44f1e010bd64f98bcf13e902863cc88ed12b215ac17a84a680f3028403c8015067627e4206892513e90cee3cc8439017a04de10a89f6814301e400a80a113f210e40a289f7026e12c47838e7d0a7627d209bcd1516f2096c62680c1180208e421d8c8d069e005405089f91a5627dc21c814500f60d1c5ad8d650b5e23d470b807918aa25642b58da50bc210a420684b11326393c4f98c130e9e1bcc1648d7b17be13d439b88591a3a34cc66a839e817b25642b580bd06ba1542050c9f700f2028409b837306ea2b2422781450ba104de279869300f301e400a813706760d0e0f189f4867727dc4fa801500f204dc48384ff028a103474184b100160dd47124273820e1a0c2a8413793f206fc182407984e627cc00a813713ea01e44fb41378c6e27d44fb89f3002a01e44fb890709fe05142c0407992b215ac17e874f11da04dc4fc83050fd2267403f867d00f10c4e3d58799084d0c164fc831d06b610e2115cc4d19aa1494670894b04550c0e29f8712848b0acc1228b2c857b2de40ea81b0813327d404c82b0851327dc17683050ab109564fb82550561005600a89fb04e704044fb422b90020d220eacc4d18020cec10f8dd8839705542a4857a8373241c260419999aa1494670894b10020a42092cd151a5627dc62682bd1b1e36441d483a5114a04946718dd9018504f6695845b14160752080c289097206142e180ff828a113a055c6ef082101ee060804c804f345468e81ca802b27ec4fb80270ad623b44fa8f050bc20fe425889f30f4e25e400a831706262d147278d531e1604f434e8485033201ec1f985c7120e03fa00acc4d16f215d462a89f313ee009c37989fb0ad623b405589f50146323460983f912f2300416484f504b6030421d834f0f4e34540d8800d171e00546d281a516b6385c782856f096237a411581450b8606341b18d7b1bf20a1207fc161091500361fc89790f4e028c78281cd0bc223b42b584b1053e0034483822b05fa05146a980d1090a066403d83f3073605841028633111503463d583c702fa040407f8342815727ec28189fd037207641ba837301a22b2405540158baa27cc3798c4d18262de46318298801b0a7c1fc84b11c7a056c2c0800d002a033c39889cf099d04de7828c4106c60dd40c68df6815727ec05583f90b0218341818145093204dc22c883b088e10d2101c56b0406118c13943e787ce15da1fec6b105fa084a155c43315090a1668f8d390a160554292409d839a027456484568147273c38c890701c211d4051413d839a140c0c983c71592021c34e8209027905de564819282ab150409dc85f0ab615dc14289c0804f27ec0138d3c80db05dc4b7402793ea27dc4fc8027083215ac47a89f303b227ec27783f90962310428882ab001608ac111814512fe25b44c08d531c4a15840aa806d07fa04ec09e807f046a0b046e242ab862e3c1473e8ee48397160c155402793ea27dc4fd89f9004e36945bc825b189a03042ba843b009a315425f81ad18c631ac2ea83f90ade35946f487a71a2a2d6c2d78e1712f2130c1788ed70e6e216c6fc8570804f2de412d8c4d018215d421d804d18aa12fc0d68c6318d627d42ea89f30de635944fc89fb13ee304c6bd87371b9a300426182c905e236842d7856b1c2e1e9c68a8ed71a3a27042a68d831ade0aac1a48c8d0f32009c4e781cb1155160e0d881e8817b179c05e413d83fa1d0c3d5813c8987304c26189f28afb2de42be43e396f22e3c1f1429787ca33220ddc1bb052d15fe690850b06ae29f2210c421056915f65c781b10655130e60086f3098515c6678855a8adb23d46288dac85ef17b44e782f68ac3168457440d9831a0364109454d9bd215b203fc51300fd0f8e0d880f684f337bc28d827886230f941868cdf1bce15bc2b0430d9bda146c78183e30a99099654c817b06220c34132454b880e)))) (q (q (ReplayFast.packedGroup 6 0x27dc18b80e1101a0e7c2a9850904fe12c406f8001096227f44e78509062e241c3dd85ed0572257c2e080950d22070402d80f904ce393c1a98e0316a6065c602400185c2130448f8dc104ce1e44000805300ea27e4147847f056a26dc4d985070ce20b1c3f281ed14122cac4a080030eca07445a9408d90b2159a035c06d13fa001c03d801b0bda23b4240856b0f3205244ac83190d62025c0b08ac507e61f9410280a110721cbc0e1884705ee1ef42bc89b3110d006e4f9800700da27f400d871b04c227f44fb89cf137e148200dc9f713ea023400a800700da27f44e789070a420384407880d0aa6146405889f313ea0a744f989f502a63aac0c4801b026a05d425989fd04a20eb41168227025206d411b806b05720dc426481b71b82048a058c9f90ac2370204ec4c510b227046c1841508f20e0c01e408d93ee001c00a809700da27f44ac879913e627d40a984b3139e23b448380e1101e154c0c2829d0a32058c266822d075a015c05882c7161e05c416a8b5280f7265c4aa8268807b37b428d8f0310ea37e412f40279af612bc09d40118b3e171c08e84e8801b1eac13680f3078d001e4fa803d013a15ac003801512b227dc2588011053e009c0468c131af6113c0a280c305fa1d3c7838e1716f2313463184c3191a345412d807b05a60304600823908760d3c5ad8d2b18fa1bcc62a82c90a5615fc676806d13fa369400680d11bce02f408140c39e0e09ac0d5847e811b0274008808d13ed027600889f3030a27dc0a78315081e24ea04bc9590fbe04ca046c185000e005401e89590ad6089418980cf01a615445a9813f059a052a008cd7b004e369403689fd000e005401e8c8d171e06c42278145011a27d4003801500da27f401e89f7004e04046f388ed089e06146468d1516f2096c626807b05a60304600843b069e2d6c6958c7d03622e3c0ea857f1a3a385c29089cb138a17846bd8da5053a035c1018381012e02f400840979bce34ac69981b11af634545bc825b189a030421d834f18fa30540cc8df902a902364f98c1313ea04942ea8c6313ee34545bc825b189a01ec16980c1180210ec1a78b5b1a5631f40ea857f1a3a34cc0cc854106b61bcc1488e17002a25642b580f71ae23c346c1840706ce02342c082fd0e9e025a008cdf90021009e03689fd000e005401e8959018627cc0928027013a27d2013c06d13fa001c00a803d018627cc09289f5018627cc70b8c1301fe2334017802718c502764fb83eb01aa0c5c258829f07da027413883fd05da0db45a4828307620d34599838b071204fc1ac81fc824b23b44ac856b13f20c14628873f0cfa1abc44884d6804f001c2ea89f7191a34545bc825b189a01ec16980c1007a300411c843b069e2d6c6958c7d05923154379852b0afe35ec68e8b8f004e150442f89070bc206c4036801512b215ac1f18d711e1a360c09283c703260a8c17e816706021d3c5538bdf0bb208a423e838306ce37e42aa41258bc206c43798d7b11da25642b58c011a2a2de41398485017a05bc4a58df9037503fe48385e113ee12c418b806d000e00f44fe801512b2030c78389f311da15ac17f824301c20b9413988790f562d145bb827101e70bf4151874f02ce1022061c9f5015326f405483bb1325025e04b89fd1a2a2de447a8737133a1fa423983e517be030c13c40979ace09d4486812504f102366c18de700f2057c65a8a0507c900f64fb80f302f6113c0a285811a2a03cc03689fd02f6001c13f813916ee178c6958c8d16f2096c62680c1084e0934392834f18fa01ec1698b5b089e05146d2801513ea318c2ea8e8518d615f410f813d055e34742bf8541012e0a840bd827b1bce09fc21382a3068e0bd45538e1713fa34546fc84b106a603fc147849d082600f404683e682731484079c9f701e500f64fc88f5133a1fa42e6898b007a144a046cce105662cb412284fb145607fc09c808c82bf3c346c1815e8207359c22d8ed706b60fbc6fc8d2b027a00446b78e071c123c346c1846d1bc2101c188400793ee05cc2f081870f4a23b42b581a9000e0fe425881810f4a23b42b581a903ba0cc438c844f02f2126428740c589620fe42b588ed0e6223542448103018a284a0c3c15b000d06060a2880d0bba12244d2849482e7001c08089f282b70fe44bc4103862e322425882fd030101ce1568c6a802331f46b38d1d1dae01ca003c9fb000e067c008841313ee03fe0bd8c89096211fc07f401193ee27ec003819f00da178400889fb000e067c079c17b19122ea437e401193fa23b44fd899f0662076c290844f002227144e58145101a0e6c2ee8be102f619fc29885f5136612c41478103049e207415a83250651001e4fb806d13fa27ec4f980f311da05cc3d2856b0d1225640d486c1097227d414e815b000e09443828011123e0bca0b9c9f313ea09fc232400793f62564344856b0f4a03cc476899f1912104c70c8007020d057e203830c81e7061c0b980f281532ea44de40799bce27ec6b88f0d1b06101c186807787ca37c413a40739a66072a036c9f700f201cc03b8397153602a40af89cf0b1e0dcc1ba840100da0094564853482bf0bec4fc40a980f227ec137839700e6273c73a89f480ef01cc1cb89cf00f201dc16f89f905f601cc2f6407793ee01e44fd835c80e70e5c03c83a512da25fc4fa8073039e) (q (ReplayFast.packedGroup 6 0x1e003809b191a2de412d800113fa0c2454c8c010472132c1a789f500aa1bcc14f84b1039a030c0c28c1305920cd40138c4d069212f46d08009001e239c4ce87a71c2e37e40178cf90fd211ca017cd7b1b4a379c142400f8002001c6bd8c8d16f2096c1848a99180208e4265834f097a27d402a86f3053e12c40e680c3030a304c16483351b4200246d287a71bce385c6fc800f004f00040038309153227d402a819e801f31341a4802e801300044fe8309153227d40038055053e12c40e680c3031a0bf478380d507d60f1c1de89f9133a0172003c0071b4a00043d38de700121cdc6468b7904b60c2454c8c010472132c1a781b1171e09f40de800f00ea1bcc01e8c4d0692347c69c84bd1b42142c029854110b60fbc4fa85d51c2e318c1ab8047191a2de412d800106122a64600823909960d3c0d88b8f04fa06f400780750de600f462683491a3e34e425e8da10a16001c02989f500121784473843d1b4a1e9c6f38e1706ae37e406b8021004d011e60980471af601e2023c1b116f201aa01ec00106122a640cf800f801200044fe8309133a12c478387a713ea27cc221802d07ee24ec14e8153030a035c02b840f02520a3c4f5804700de178411782c7024d00260038c8d16f2096c00083091532300411c84cb069e359c0d88b8f04fa06f4004807500da12f46d085af06b61bcc6d287a71bce385c6fc800f00020c2454c819f0011003e62683491a3e014c6b78f0d0aee381c7048a0308da37842a58c52801327e418484b11e0e27d44f98443005a24ec14e8153030a014402b840f025209441a989eb008e01bc24d8ab300e213a40048517089210fc31482dd0419001e4fe8001001e0c2454c89f5000e2334042808d007a000418484b11e0e0ed41dc8ba9168a28c428782ed064e0d3201ecc8d16f2096c600823909960d3c25e81b1171e09f40de80751b4235942d786f3139627143d38de71c2e318c0e689bd182606cc68f8eb11af6178401e408d93fa003c000830909623c1c16b8b451af6021439b8c8d16f2096c54c8c010472132c1a784bd03622e3c13e81bd13ea001c03a8da10de6272c4e288bd0f4e379c70b8c6306ae37e40e685d5012e26f460981b31a3e34e4285819f189a0aa466a8dd7011a35c4035408593fa003c000830909623c1c4fc82d7168a35ec6468b7904b62a64600823909960d3c25e81b1171e09f40de89f5000e01d46d08d670b5e1bcc2f089071396271445e87a71bce385c63183571bf207342ea83cb137a304c0d98d1f1d620214000830913ea001c54c819e810b31341548cd51ade025c0468d8f1b220e8476c889f114a021417e89590ad600346d640978702091c2e385bb0d3a05dc010408586a6084c2478c84800f27cc49d80a9081e001a03dc3c7023500f639b88e713fa267402f8d651bf229c46b7808d1d6e2c8c55387e904c607d43d181a2805f359c2d78d2b1db6217c1f78a71050a35bc7038e091406360c27b815e801f003c11189f7001e27f401e8015133a0004183841d09623c1c03d89f3005e03541f589f5039a0a7c06c83fd078e0ef402ec4310ad900be000841d001e00f44fe8015133a01ec4f986f3182632345bc825b189a0304600843b069e06943d38de71c2e0d5c39b8df9171e09f40d882bd1b420a4468f8d390a1627d40e685d518c60aa4115854110b600bc646803d000210746008b7904fa2e3c15e81b1001e27f400a899d00f6304c4f986f30522347c12d8c4d018210ec1a78d39034a368428589f50baa318c154822b0a821e9c6f38e1705ae35ec483805d156e1d6c10c841319122b2415c84c0805f35946b78cfb082a34ac1be890f11ce178448388dd08fa017c017855700422a9c3d583c705460bd202ec8e70bc20e4421e8c6303622e3c379801500ba00041ab8c4d13fa1cdc6fc8b79136e26cc695837d1ae2023404e838100422a9c1e087a3010901ee4df8185175201ea042c0f5015500f600084d5000213e400788e70b5627f42f081db00ba1a241e982f90c9a193c2af803d123e14f4554882b010a153a02ac9f302a60a92008c9fd133e1e943448be11a460734008830a807b27f45f081db1a45003e290803d01aa27e400083c5061e27dc1f5846709620b5c1b88f0715920a6c1a98055001e0cb40ae403d9ace27e46468df900022de412d8b8f036200c4205804d13ee34ac1838e17083a1e9c25882d71af630044fd8de71e0e0ab45a28725069e06b473985af012e1bcc4fa803d0002107404b89f70f4e067c4fd403d989a07540e685d51db626f41ad8c13052229c46b78f0d1b061054631810f121a15a423c803d1c0e382450183fb0705025e00089f913ee0b5c18384b11e0e2d144f9818500f7084c14e89f4806300c42ba40219c0e38245018aa7129a008203acc6318d627d419a821f00ea038c37f823a80eb3134297406d9a563b6a035cd2b06f9014e1d58000804b000412b40218aca041a00dc9fd139e086a000c9f5039a0002003ca5b030627aa000c9f7000227ec0ad801b000e01b44fe88ed0bda273c3988001002a1c6c1308025093226ea00dc00700da27f44e78001002a1c6c00d89fb04c227dc18b87950bda23b46e684b10ad6117c6a981a9018a069c2ee400180da27f40038be500d60c8400d800700d601b44fa87bb004227f403d85ed139e2f94483834702ce) (ReplayFast.packedGroup 6 0x14677818b031a147402b8e8313e9015e02b816f000a33bc0c5818d0a3a10340ec89f91a1a239c1f44057800a11dc03686ad12b2015c32485bb048d01be30d861d158901b6002837703b2124472d856b05d20de44fd895916fa27cc356856b07a101ae4fc8ce3144e22544f7877d0a0e02b202ec5d5189a32346e7834f171e017476d405f80a2148a02ec053094100f605d89f318261bcc01e4055992621c47988d0b12563cd46a58e071c12280c500846d052d012e609804b13e5014602a805d052627d402a851103ca014402e81eb13e61ac43c982db00a2094a02ac20f00a301744fa81e713ea017c02889f500ba032c73681eb13e6241c4fb82fd00aa27ec19c81f080ab07ac4f982fd0e3212c402e831703be0fe4244842503420fe40f589f305fa2564330854700aa09043a7856a80a327d44fb805d019639b4483807d13f6014202fc05d090d00c663e8a0b0061017601c89f70f4e27ec02e805183d60142018cd7b1dba3ba4454803080bb00e412b40599aca27e44878d89080e0ccc21b8f4a80973004282403d858a003201cc521007a017402c8039133e25640f589f30e32017c02e80391232012a02fc687123a076a02ec9f5007200f44ac81eb13e627f40f28e7513f2238c29981eb13e600d47368050807b01ac01c89f5007a01744cf8939139e256434481eb13e61c641ff8a4b123e0aec38f86af0a8a055c02f869680d700e44fa803d139e07ac02888b480bb00f44e789f503d627cc01c805900ba017c73685fd120e1c6406d81db1555017e0f5803900a1017601c803d047e01660f589f300720fe43ea819e807b27d401c89fd03ca00f4550405193e6067a01ec9fd0b6e00e64fd803918de27dc25883f90d02113c0a28d531c9e0d0201cc05113ea27ec0f589f307be01444fa8f75134600e44fd89f513ee100c6008d2b00a23dd46f480550ade0fe46fc8d7b1a2a32340f58c1303de39a4256803d069e31f425182d316b627cc37987371b4a241c7318f27005e101c4e08edd14160cd41628f6880ab12c41fc81e509da144426f800b02a100e647185ab0bc215ac3d284dd00720d7a028c9f713ea27e44fd89ad139e27d44fd84b107f2100c73c82fd089e012c0a28d5309a5012e22781db0bb900c6203802f87de200a012cd8315b20092013cc0103de27047748d8f1b220ea450588a5032a1572012c47d082a200a00ccce112963cf42a140159e7a0aba008c9cf077d003e2038f46801b3b5427540099af6001e78d8f0d1b060da2002c00713ea001400089f709620c2473e8f0706c5001e00084d513f2239c00385e1000a10344fa81e50012009421e8001043a144426d8507009627dc25889591c9e10c4013800d00ae00d4151807a801b10f40b380568013009400485e113f2239c21e8001000a087402c8015133a103402589f709622564727837b0862015c509864b0ae6159440b858c801300041878b7904b6001c0d88b8f0062102c21d804d18c60094600807313ea01642ea81af035a04b4626802f05e236844fc8015133a00140e98d65081a14446fc804b0de6264c60989f705320d5c3d38cff12b23ccc6f38d030e6e10c47238055198e33ec20a8d7b1b0611f46498871001234ac4fa80590baa001c5c78b79004a30043798c4d18c606c44fc8015133a003a004c90d070628046a587ff1a163b447058e071c12280c2358039048e239c2e385bb00220024006801904ba029a007c00f00a101564fa80590baa001c5c78b79004a30043798c4d18c606c44fc8015133a0154007c00f1919016600084d513f20014206804b134616ac47384dd0bc200943d284ab0072000410e89f70962256472783848043099c01a400d920e17847038e0900422534540800c80af284c0e482b4803727e40b5816d11ce006a02ac0b303d2347c1544053869612941ca4051821e27da023c799063100f610889f4805f0e3c1954007800a000400389f5081a27dc5818309096238941ba8454804f1e6408d8e1b07d1006e21089f8801333e40b2810a800f002400a89f5000a001c0f2829f0a2227e40008265081a012c00d8007000a103402589f513f20794000800904ca144458f8be3002a26744fb8431061212c44ac8f071c9e239c02f8a1301ca1a0c1f482c102360ac43d582eb02fa002c16882ce803700d426d83c707fa141c08d88e707d225645d8400993ea00140f2851113f200044fb801b081a0c2425884f114de0e3472784990f4a239c004401b93ea0a7c4f98059030604840bf82ca800f27dc4fc8d8b000e27cc4fc88e7000a27d428880010f4e10344fd848112b213641f481d30a0e267426d4017874e0fa2008c48113f21e0c2068499074e13641f44007800a105c0004005800e27f44e78004801f27e424087990d62063c03f4005800a001c2f6874a800b00144fc8007026e003c4fe8015000a27e44ce80070862004420e800080231e64358856c800b27dc0028007014627f2002c9fd000e0014397872d0371001600389f31b160004007818513ea0a744fa82d713e6054c07480570d1612c426683c51912046428f8b5309a21d5c043850707260b7404c8629000a07f2007c9fd000e000410e871b04c2264c00b89f30d6213542f689fd0e36273c49a82a313ea006c344801112b20d12003c9f70002001c20c400993f216ac1c284450a29))) (q (q (ReplayFast.packedGroup 6 0x50a014c9f70f4e27ec4fa8005001600b44fb83550086241c0e6828108de01bc03c82710bc2148408482890051000e0018404805327d4002800b1b9e05140e682810196233c1bf80650051021e6fc87a71bce02b2042c0050502014405f401f800a007a007cd7b0c2e14b400740559db60152031c90d0706024a02acde713f635ec08684070126324c01588710179004600282810a1a1224217842b00de07ea005c90700aa27cc38c800b01c220340084055800a01547b5401d800a08dc00e811f00c6127c1184049800a002c6e7400180020122040c0010a6d0096000802480b3000402c4031800200c2017c001005d0046000801080ff00042d9407b800207da037c001010d01ae000875680d300040fc40578002075a02ac001038d013600082d88083000470a403780020c744fe403580020502010c0011695005e0008112802b0004088400b9b0a000600089f9011500064fb800100160852006ca0b18fa35ec006810c8003005400589f30002078200ac069001727dc01b803500020a040ec80cf004209c4136818d001627e43f4840d096200544fa808d0a22081c02b80c6802b00dc01a8001050201040ec802104da063400589f90e6e35946468d15002e01446268c0103de030402682d30a5239a421d834f16b635ec6de8df9019e1fa44718da518ee005401b803500020a0402081d900421c2c136818d001627e439b8d65191a345400b8051189a30040f780c1009a0b4c294843b069e2d6c2068d7b1b7a37e406787e911c625646d28dcf011a14445c78de700ae00f41f785070e823b5c2c88a25019218bc2898407012d005663089a1043e3b5c32a862f080e0d9c02a8507014e02240358cc70029015606789f90fd200d400b88e30e6e3594000828103b201446d28a250e86379c02a400b806e00d4000800a808300dc0108710806b27dc1848a99006e00d40028040806b00144fa840d019e00d44fc88e30502076428880570a0e1d04097892d14260084385806e806b00dc005c281013e076401a800b010100de0ec803713f213cc0428375006e27e403d89f7160601fa01bc08b13ee01ec0ce8017019e113403d88e30d6225640598a9b1392273404a88d9102e209c00280d10d62033c3a786f10dda0c0c01b86630c2503463bc8ac4812b033c22680b313922fd44ac86b10ef212da03dc01700f605ec077808b811627d203dc9f50116033c05987790f1225645d88001050207644e689c900a227e447186050b22198c283809503f604fc03d40b3802e2c2a022ccb500733c740594015802e369401c8044801b31340068a0b0746005429640939b3e3c0c1738092819f27ec04689f48033313476e80191e3d03366f489fb1b3e3904216809280b73134006805a819305a44218dad0f562aea062cd4110263504408806a8187023c1ed80f0817b024c2da40bb880e0ccc05840b39b0601da01dc03b1b4902c66f489fb1bf215bc05640ab93ea318c29c4061839a028c25d402b9972378410b4029850201840ae802b005202aa007c3ef001d02b643680ac801f21b400740ad9e8e024a007c00f012502660e680510401024e04c80931e5d01f603e800481570a041fa400b8016066a054c05101d9029e0288b3e8147014474540a180a2384a04fc051175d02760288c4d018208840ac8c12813710ec0d284e080fb01f4229403d980200f204ccd0b09ce002c49540978016114202ac00b00a901160058044802300444fe409380163cc2010c00b0041023600585868117002c73b4087876e27f201ac00b00690216005869280af002c26d40399af61cdc22e400b93ea103428889f7002e01440e9803913f23a0c1ba800b010a2b246e58281175e015c0454085807227e4741837513ee002c000807f86121034272405180a2001201cc9f700fe05142588039037e203c40682a71e0e39f404287e911c626744fa8363070d00e6042807f028a005c0ec84ef0f4e1e0c0008039085e0edc0824085881a01fc00b89fb000a0144140814509de12c40ec8dd11cfa3c1c5f289f50a223a34005809e80ff005c1bd407d80a2064203dc799058501d6487847080b7282c00d40259af61cdc012403b800a0c7c00280cb13ee1ddc00b89fd139e01ec03e801713fa00141db828b00ea27cc19087bb0bf203340c6803b1482016c03f83c900f2262203fc017056e27f44e7807b0ed501f603e89f9063a070c3c580170d1d01f64fa813509a227d44fb807b0b8e0334002828c80f701ec00b89fd0e5e1cb44e781b880f7005c4fe89cf02f627dc066874513ea0c842fc807513e61eec0bd8005124e0a8406581cd04960144064407981e2194203ac9f503e60012032c3b3075e1ecc07885c70ca21612030c06100ca03c2039c739000a0a04286805713e9006e626801a80e301bc2d089a480db0d1c11e4057830a09dc5594047850212a2019c03d1309006e6638019066d005e4fb8005002e27cc7b54017803627ec0368017000a032c2b181670c16177c677847705fa046a00dc317002e0014065806d003627cc2b185731b9a059c37785650d5a182c25a86c48037100400280510126006c1248d8b085e0daa00bc377002e27ec20081d913ea2b8200dc9fb0802123200bc01713e603340c28032802f015c00b83430036011c15a4017868627e447389f9081a05bc00b89f480af) (ReplayFast.packedGroup 6 0xe00289f513ee000c4fd802513ea0014005805100220124483800313f6379c6468c4d05022f3c6098221171e014c21d834f1a56345463e809b039a01cc07d8007180200f41628a0b005209c42d480cb1b4a318c3a48019001a037420380271bf200ba012c9f90102238c01087e9025e01fc4ac82b90be6009400480fc805327d4002800313f603ec003895900160044024890705022f3c4f981cd054600a46d280cb0bc2233445e856b0e161d3c121806c805300144fa800b191a0144626828100222f3c609822100922e3c21d834f1a56345404d801b0006379c07d8007007a00a400289f5001632340288c4d050200445e78c13044201245c7843b069e34ac68a8c7d0136006c30b80031bce35ec4fd80fb000e00f4505852d082a101c04982a3120e27dc4f98015002e381c7048a03017211b446588bb00560fc46b340299bf200c2012c00513ea002c008804901cd00264fa8005001602d2003c9f5000a002c0334003812227d400289f7002212c40048d151a56002c0288049171e0a045e78c4d191a125c01e8a0b1826028c110843b069e31f40d281cd000600144fa89f709620024539800b191a01446268281179e304c110843b069e34ac68a8c7d013607340128c1b0846001c05b402593ea00144fb8011096200246f48a730b0215bc68a8d2b001601440248b8f05022f3c6268c8d092e00f45058c13044210ec1a78c7d013607346b28d4f0b8a009400289f5001601440088049171e0a045e78c4d191a125c01e8d2b13ee304c110843b069e345463e8d651a9e282c60082c5014601cc1198a27198e3c340148075196a0d22014c00513ea002c0288c4d050200445e78c13044201245c78c8d0136359424b803d1a5627dc21d834f1a2a31f46a785c51416028c1198a27198e3c3425880091bd2105405840258e86020c56482ed0052331c6fc8024800727e46b386151a9e289c6bd814d06c2000c0658da5017500a64fa89f709620acc03e400980120012013c00513ea002c008804905022f3c4f98015002e00fa008c011120e0382008caef000a05140148011004e00244fa8005001605146bd80291a2a11bc008802700061cdc0518d2b191a014462681cd013a373c5c7828109c610ec1a78c7d013609c44fb80071aca03146de8d030c5e00b4505803d007602ea016cde90c5e10546b287371af6331c6c1847d01610026037802c800f27d40028de90016373c5c782a1182635ec6958051189a07341408073191a023c281866d187e0264600803d0a4e0b145058c6300320d247748cb5082a001c0584003800a27d46958c8d00a231340e6809d1b9e2e3c14084e31826014c21d834f18fa026c13882a113ee01cc4fc8d67011e140c33684fd00be30fc04c8743180200f42938d0304120b145058c630692016c7748cb51b0624340048367005a033403b83831b4a3dbc171869d00063c42016c00513ea0734140805104b202142444027800a27d46958d15001632340288c4d039a11bc04e828108760d3c63e809b04e235ec2ea89fb1bce01bc01389f5000a002c4fd8dcf120e0734140846f04e20a8c27189f3156a1fa401686fd1756233c17e895900d215ac2ee88390e9e1704532806c804f27e46b3801b0a4e009c01a82af000a27d46f38c8d00a231340e6846f013a373c5c7828109c6304c029843b069e34ac4fb8df918c602ac0258a0b007619bc1f78054806b00144fa8c8d00a231340e6846f013a373c5c7828109c6304c029843b069e31f46b3827113f2006c68182a1052a32d44868df90156282c79c8ee90012360c20a8093015a3c541c1402793ea00146958c8d00a231340e6809d1b9e2e3c14084e31826014c21d834f18fa09c400d8d030136149c4f989f70baa01cc28086bf03f60a1c600870b027e1264631856b058a210c02d80270e9e0d242ec8d83082a32d423e8062803700144fa828100a20452008c00513ea34ac0148d15001632340288c4d039a11bc04e8dcf171e0a042718c1300a610ec1a78c7d013609c415082951af627dc00d800513ea002c02881cd08de0a0413882a1052a27dc0a2812b000a27d439b800b014634ac0148d15191a014462681cd08de02746e78b8f0502138c21d834f18fa026c13882a1052a35ec4fb81451bf215bc1fc8f110912004439a84971bd23594062803d1b7a340c5058cc70049006e6f380350e6e37e463180ab14160e6401686fd07920f0c1e78c011aca11a4162805d0036009201ac9f5000a002c6468051189a0734237809d1b9e2e3c14084e31826014c21d834f18fa09c4150829513f2359c39a83d507ba0f241b28da50a4e340c1f780ab14163ba420384691bf202b2016c80d00d2305a014c00513ea35ec69589f70016014462681cd050232346e78b8f120e12940608029079a0f841eb83db173636944fc8d650bfa16a439b84e3052a0a841a5809b087636f41a7802d13823b6c055402d880e0ccc2348086805300a400289f70f4e01bc4fd4029805227d400289f700161e9c4fd8145039a0a04407880d103e20942378271005a27d4002800b050211bc27189f31b9e241c2098035008212245248c1719ce0cf4023402d805a141c01080a913ea27e44fb8233046a18a41058207126e2f2423d8b0f0766141c0268146805b00144fa8051039a0a0431a89e500d61d8409f81c50142)) (q (ReplayFast.packedGroup 4 0x11242258441003a1d9a012c9f5000a002c0088049120e0a045e789f30bc201b200dc00513ea07341408051058e1f94011801f056100664fa800505420a5400183db050201440e6866d13ee0c2419e832f0ce601e406185e1021204c40ae400f93ea0014001801113ee002c3d38de71bf2014402489071a5632346268281179e304c1108b8f08760d3c003803d1a2230041628357013601cc16b8da50692332c00780270bc100364fb800301d5001e4fb8ea7000727d4002800b13ee07340018315014a00144fa800d1bce00444fb8003062e36940058c8d00a231341408bcf182608840248b8f08760d3c6958d1518fa073418a80af000e006c04d803d14161a541f78edd18020b140398d7b021a101c04980450691003600289f500160a0400881cd13ee000c18a80af000e006c028808f062e36945368c8d189a2f3c609822100922e3c029843b069e34ac68a8c7d013617540398c1b187e1d0c63180ab1802012c6bd8617040e082c50582c5055e003465a840700720d9c20f80cc800f27d400289f911c635940058281002207344fb8003062a0c5c6d281451a2a01446268bcf182608840248b8f191a026c695843b069e01cc483873708c2236473681170be6300401e808300fe0b14249862d0e86028c1198a2700660d2465a8df900b1) (ReplayFast.packedGroup 3 0xc9f70006106400289f500160a040088bcf13e6001c00689f9002e0054471807b111e11342bc803700020afc0384001800a27d400689f911c6015c03d87e90042002c040895900a20a045e789f30e3201bc00189f7039a02bc00482b900821e9c25880610002013a006c9f5000a000c003895900160a045e789f30e320734006800f015e106c00482a30e1615ac15c874f00820064021801b0049006600289f500160a0400881cd001e02bc15080510cda000c14a89f700de0124483800d0836002400c83d906a20e345e789f30e320ae402084b107b60c2419f80790186178412382e50212008c00f855904aa))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 9, ReplayFast.get4 done.1 0] = [0x44008846000004020009000000004000880004000000820000000000000, 0x4400884600000402000a000000004000880004000000820000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x44008846000004020009000000004000880004000000820000000000000, 0x4400884600000402000a000000004000880004000000820000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 9
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008846000004020009000000004000880004000000820000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x44008846000004020009000000004000880004000000820000000000000 (by simp)
  refine peel_all [53, 59, 86, 103, 107, 122, 156, 159, 173, 182, 205, 206, 210, 215, 219, 230, 234] 0x44008846000004020009000000004000880004000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400884600000402000a000000004000880004000000820000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4400884600000402000a000000004000880004000000820000000000000 (by simp)
  refine peel_all [53, 59, 86, 103, 107, 122, 157, 159, 173, 182, 205, 206, 210, 215, 219, 230, 234] 0x4400884600000402000a000000004000880004000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
