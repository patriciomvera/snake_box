import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14224447889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1822844e821) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1be36c6b8d3)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x17627c4d893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d479873)) (.fork (leaf 0x1622bc5388f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0xcdd94242)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15229c52889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x11d88a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718a3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d44e83d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19226444809) (leaf 0xdc5b124a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 8 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xb5d64234)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0xd55a3246)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d44c839) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762b45588b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xc658523e)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x12781e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 10 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c698c7)) (.fork (leaf 0x1a22c448889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x107145) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c53867)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xb1d5c2b6)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1de2c45782f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xd1d9c244)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b859)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22c454889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc2d7e23c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822c457831) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19626c45883) (leaf 0xdf5b724c)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2744c895) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4f01e)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xb9d6c236)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x141852))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xd8daa248)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4778b1)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x102175) (leaf 0xc9d8c240)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844f891) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1ea3946a8c5)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0xe3dc037e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16224446889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c71867)) (.fork (leaf 0x15629c51883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1ea3cc728e3)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1de2fc588af) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x122814)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xc0d7a2f2)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1be2844f897) (leaf 0x10de14426))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x14167b284))) (.fork (.fork (leaf 0x15623445883) (leaf 0xdd5b324a)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 12 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63897)) (.fork (leaf 0x16a2744a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d452825) (leaf 0x139842))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xb7d68236)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2bc5382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x124818)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762bc5582b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xc7d8830e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1c22844f89d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2d459893) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0xe2dbe37a)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 14 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x13625c49883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11a804)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ba2744d895) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1942a845)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x123816)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1722644b889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12222408809)) (.fork (leaf 0x1822e45a839) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3345686d)) (.fork (leaf 0x1762bc568ab) (leaf 0x13c848))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc4581300)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4568a9) (leaf 0x143856))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0xe05b924c)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xbcd722e2)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x2023846c8a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133836))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2d45689d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x13224444809) (leaf 0x12589a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1762744d88b) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xcbd9031e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744c821) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1a233c668cb)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2cc51833) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1288a0)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 7 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62dc59893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c718a7)) (.fork (leaf 0x14e29451883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1f63cc6d8d3)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x620bc1682b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xced96242)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16e27c4b893) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x1722a453889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xbfd782ee)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5d8af) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1428d4))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xdcdb224a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 8 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13a2644a893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c460881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xb6d66234)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422744a81d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45d8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0xd5da4346)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b22844c889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2f45d89b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c678af)) (.fork (leaf 0x1762bc558a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xc758723e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239462865)) (.fork (leaf 0x14227c4e891) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2023045f8b9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0xe25bd24e)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x12e25449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1722d452895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb2d5e2ba)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1422744d81d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1de2bc558a7) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x102a03) (leaf 0xd259d338)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13225c4a889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3945686d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc357f2fc)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da39471865)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc48831) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x15a2444688b) (leaf 0xdfdb824c)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xbbd702de)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1da3345688d)) (.fork (leaf 0x1822f45a8ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13d673282))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xd9dac248)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1762744d893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768d1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xcad8e240)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844e899) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1de39c678c7)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762d459833) (leaf 0x14968b288))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0xe45c1380)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 14 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16228448889) (leaf 0x129822))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10ea1b)) (.fork (leaf 0x1722d4598a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1662ac51883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb0d5a2b2)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23746689d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1de2c45788f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xd0d9a244)) (leaf 0x1de33c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c64859)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x11e80c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc54831) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12681c)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7)) (.fork (leaf 0x17e2dc59897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xb8d6a236)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a2544681d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xd7da8248)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13e2744d88b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x120810)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1ba354668c5)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2d459833) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0xe35bf37c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3646b897)) (.fork (leaf 0x16626c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xb4d62234)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d88d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e638c59873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0xd45a1246)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f23646a899)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x15222414809)) (.fork (leaf 0x1722d454839) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x15e2b45582b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11f80e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ca38c52865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1622bc568ab)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b454831) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0xe0dba24c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 10 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc53827) (leaf 0x125643274))) (.fork (.fork (leaf 0x108a0f) (leaf 0xbdd742e6)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d45683d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19224444809) (leaf 0xdbdb024a)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1622bc5588f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x121892)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c22844e891) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ba36c6a8d3)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x1458da))) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0xe65c5250)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16224447889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844e821) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ee3cc6b8d3)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee19c1b827)) (.fork (leaf 0x1762cc5589b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xce595242)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x79072)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a472869)) (.fork (leaf 0x1622a453889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbf57723a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea19422825) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc56891) (leaf 0x142854))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xdc5b1360)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 8 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 4 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be35c69897)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e460881)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xb6565234)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x132834))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0xd5da4246)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10e1d9)) (.fork (leaf 0x1722844c889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1762b45582b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xc6d8623e)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4e899) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2bc4f83f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622b448831) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x12789e)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [87, 79, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x340580a012223846010) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2e45a895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c63867)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xb255d2b8)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422744d895) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f62ec5583b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd1d9c336)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x10d197) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x12620c09803)) (.fork (leaf 0x1f22e45b899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3946686d)) (.fork (leaf 0x1d22e454889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc357f23c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da394718a5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec5789f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e22c457891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdf5b736c)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5602c)) (.fork (leaf 0x16e29c4b837) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xba56d236)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ba2744681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xd95ab248)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2744d81b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13e84c))) (.fork (.fork (leaf 0x108175) (leaf 0xca58d240)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1be35c678c7)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0xe45c124e)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a224446889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x10d1fb)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c629c51883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ee3cc738e3)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4d81b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2c45782f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x108177) (leaf 0x122894)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a839) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722a452889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xc157b2f4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d2394718c5)) (.fork (leaf 0x1be2844f81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822fc5789f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x13623c45883) (leaf 0xdd5b3364)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 12 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1aa2744a893) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x1722dc4b837) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xb8569236)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x20220438861) (leaf 0x124898)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13e2744d893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2ec5983b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622b45588d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xc8589310)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da39452865)) (.fork (leaf 0x14227c4e821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1f63cc5d8b3)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x144858))) (.fork (.fork (leaf 0x13e2444788b) (leaf 0xe35bf24e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 14 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c63897)) (.fork (leaf 0x16625c49883) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xb4561234)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e638c69873)) (.fork (leaf 0x1de2fc578ab) (leaf 0x140850))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x123896)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b235464859)) (.fork (leaf 0x1b22644b889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e2b45588b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xc4d82302)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ca38c62865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc5789f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0xe05b9370)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 2 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13e2644b893) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d239c54869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10416f) (leaf 0xbd5732e4)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1de33c5788f)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x15224444809) (leaf 0xdb5af24a)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1422741081d)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x121812)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844e891) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1b235c6a8d3)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0xe5dc4250)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de39c71867)) (.fork (leaf 0x1c629451883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1d239c728e3)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762cc5583b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2c45788f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0xcf597242)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc5a899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239454869)) (.fork (leaf 0x1d22a453889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xc05792f0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4b88f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc56831) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x13623445883) (leaf 0xdcdb2362)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 8 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 4 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 12 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae34c63897)) (.fork (leaf 0x16a2644a893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238460881)) (.fork (leaf 0x1722dc53837) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b452825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11b806)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x17a2844e88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10c15f) (leaf 0x20238440861)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd65a5348)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22e44c889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xba1540e815)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xc758730c)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239452865)) (.fork (leaf 0x1822844f89d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2023045f8a1) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0xe2dbe24e)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 10 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be3646b897)) (.fork (leaf 0x13625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x107147) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xb355f2bc)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2ac5382f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x104a07) (leaf 0xd2d9e33a)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1422644b889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a899) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc3d802fe)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea394718c5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5783f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c457831) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0xdfdb836e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2744a815) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5b036)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23a473869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a844))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xbc5712e0)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023846c8d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822f45a89d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12581a)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b62744d893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xcb58f240)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844e899) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ee39c6b8c7)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x128820)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1a228448889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x103145) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ea2d459895) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c62cc51883) (leaf 0x1378be))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xb155b2b4)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1622bc4782f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xd159b244)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822e45b899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722c454889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11e88c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239471865)) (.fork (leaf 0x1be27c4d897) (leaf 0x134838))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c457891) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x15626c45883) (leaf 0xdedb624c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x87)) (.fork (leaf 0x17e2dc4b837) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xb956b236)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2744a81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xd85a9248)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f636c6985b)) (.fork (leaf 0x17627c4e89b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4778d1)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x120890)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f899) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1da394668c5)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762d4598a3) (leaf 0x148689288))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0xe3dc024e)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a626c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xb5563234)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e634c59873)) (.fork (leaf 0x1de2bc5582f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0xd4da2246)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b23544c859)) (.fork (leaf 0x1722644a889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45a899) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762b4558a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11f88e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c456891) (leaf 0x145683286))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0xe0dba372)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 10 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x73066)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ce2bc53827) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11d80a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x13f677282))) (.fork (.fork (leaf 0x15226444809) (leaf 0xdbdb035e)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1762744d81b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xda19416825)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1de2c4578ab) (leaf 0x13466127c))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xcd593242)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239c718c7)) (.fork (leaf 0x14227448821) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x12223c46889) (leaf 0xe65c5388)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 8 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 15 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a9a22ec7a315761e8222dc77b15f21de222cc84f149d115e75a81bd1d6d115629d8914887710ec518445393be114629d8634883f1f6c20f444d8d362bac35044458f5625343be443b89aa2b2426b443981a2065a21bc2f1079d108651c817b0781107e3ec8196883b1ae451a441b8206066a20cc5b115ba16ca20bc7a90f56293a20aca330ae22b742b743eb820a0e840cd81570ef10fa64e889d9149d0f463a487290f310f3e1648a9905950f360ab819a879720d4581882e879305b40cd43c78f362be43cc43c58e2a26d447841c3838628e21cbc39714750f0e51f83a305690f060df8a38877f18044ef8634872706f41c943bb83360e8439187a0807f28f416282cd007e0bb40cc4143905a050c41943b993c218d21dbc1a50bee146428843b582020b7a1d9c9dd0f8620b21d8c9fb1366255c50b43af946a1ea43d5861b0c4626cc4d78a4f0cae0e821d6c79d15ea1e821d5c9b9137a098a1d4c9a9160a26921d1c8c71192065a1d0c7a703350e7651c8183025a06fa1c8c83d07210e6611f824103290e5e11d8807072321040cd438f8a6e2324288438d818e03240cc43878f821f140cb423b9476200c0ab8806846708dc1198194805f08f411d81948053067c518804500920664014802f01890e0e76b8ee6852b0a5469a4373852a34ca1b3c2951a610d9614a8d2e86af30ec62243559876310a1a9cc3b18810d4661d8c3e869f30ec61e4219843230da1a6c21918690d1e10c8c32868b08646184341843230ba10dc21b18310cfe10d8c168677086c60a43398436304a192c21b18210c3e0598c088613096c5d942e184b62ec216ec25b175d0b4612d8bac858708445c842bd843a2e0215dc21d16fd0ae65b78b7284f32dbc5b8420d96c609e41068b54856f09e45a84213945a084a15aca3f13ba1cbc48a42ab8b762aec2dc42a9817e28c214acd29035234aa146cc1b0a4e3072142c1f70a7618da010ca3101760084060427d8096011213bcb89171608be21b8a34843730340d28c0e843330ac616853c841f306c5408c1c8237311c624811b0aba28ca047c47f011e28e2105cbf917ee29ec5e640af97c202bc5f140b381662fcc5f08be3040202cc12c825b17e607bc5d18bb3178a02cc12d821104072fcc0f78bf517b22f6c5e68bc1176209f45d04201976e29e45dc41ef97c62f845cc8a6d173502ce14280b304b62ed412c8ba7045e079e5cb821d170e080c100820b041e08640f781e71dca3b8c58b41e783ce2c920f7c1ef1665086610c8b3c841f083c5a5420b84162d6a100c20116d5080e10d8b788167096c12c8211043a2dbc050cbc917962edc5dc8bb317462e945cc8b9b17262e045b980b3041a080c5a98b55169e2d0c0508b4081672d8c5ae8b5f016609da142c25b04b20844140cbdd17be2f3413d8bc517662e9413ecb91171229a45c5427b979a2edc53a8bb884f309e459f819d168109e61018b4284ef1334518425b975206ac5d54259842208bc5ca42118462096404ec211041a080c5b28b6716be2d4c5aa8b4f168602745a0425996de2dd2118c21d170508be1118b6f044f086c5bb4223970a08765bd819f16f9086e100821116d10806105820116b1082e107820b1691083e10c820f1675086610c821b1dc63b8458a421b83ce2c8a10cc1ef16610846100820d16ad08061058201168d082e107820b1671083e10782111dc23b7c589421183ce2c82107c1ef165d08361008203168908061058201166d082e105820d1dbe3b74588420d83ce2c7a105c1ef1659080e1008b350406082c76d8ed91619082e0f38b1a840707bc59442018402080c76e8edb161d080e0f38b1c84032cac0f7ca2d164d079e5148b1883bb0024557800a83930024556800a837b0024555800a83770024554800a836f0024553800a836b002454b800a835b001452f80068357001452d80068353000452b8002834b000452a8002833f00045298002833b00045288002833728bc5158a4a833328b45148a48832f28ac5178a46832b28a45168a448323002c5138008831f002c51280088317002c5108008831327cc005418792de002a0bec8b3001505b63a2800682cf1d0400341598e7e001a0abc73d000d055639d800682a71ce400341438e6e001a0a0c735000d04fe399800682771bf400141398dea000a099c6f10005042e283800282131414001410788ce001a082c465000d040e231800681ef118400340f388be001a075c45d000d038622d800681b7116400340d988ae001a06bc455000d034620f8002817b106400140b987a2000a058c3cd000502961e5800281430f1c001409d878a000a04dc0070782001204bc003076e0002037c003076a0002036c00307660002035c00307620002034c003075e0002033c003075a0002032c0090752002a031c391001101861c7800880bf0cfc004405985560022027c2a90011010e10d800480830804004403f820e001201ec0e1000100ee03580048073019c002403780ca001201ac061000900ce0208000806300fc000402f80720012016c037000900ae01a8004805300c40024025805e0012010c02d0009007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x139c06143cf879e28f2264c8c9099111362268a3885bf0b7c51f461f8c3e28d230ec61d14691cee3118a348e7315e4519426384c628ea381c1a90e051cde4798a3c8e6b245c51f4733923e28fa38cc919147d06f60de89f88e0f06b43a34701922a28fa37ec91d147d0e6e0e4839a8d3b1a7451c46998d3228e2234c1ab08d11bee4028a3a80b7113c516805a8df3201c51d41b7836e22ea162c2c514791bd60d280e284c3098451d426584ca28ea135c26b14750ab60db82ac84d309a451d46f3833e0112166c2cd14790b261648a3c858f0b1c51e42cb859628f2173c2e7147d0b961728a3e85c70b8c51f414d829a28ca0a3c147146505260a48a328297052c5194511834a1442378c8f514791bbe47b8a3c8aef15dc51945718ae228ca376c8f914791ba60ee8a1e8d3f1a7c51c46e78c3628d2371c8ef147902ee05d8a308d43071451c41c7838e28e226dc4db14611a5e0cf842289bf137c51844d589aa28c226ec4dd1461135e26b8a308cb31a8451c43a78d2e28e217cc1dd074d0bce17982f91499195e19d86591802082c5fb8bf9180613ac5188be317ce2f4432b86d7976e023c5dc46598dae19645f18be10dc619645f086d700f6195c5e98bbb05a21b2436582bb04f21b9632782b7169a298c5a746e3979a2f44100865680f72edc03d8bb88dc307ac0e546df9bd614fc6f6414594721a64570869c8117051451940878116021c0ca46dd8d5610d425e43b38e5e0eca2e3cc7d0b8e31fa1e2c3c5147903060608a30862b0c54520464f8c9e2d8232cc65917d5117e22f8eaa8db3117c75446d78cb22fb2365c27717191b262fa8b9c8d8f28d421986bf946a191c30f46bd999e192c66846b794820c7c19983148d6b28d4527866b0c92187a357cdeb108637b234dc17503361a360d681988d13343c0fb8d0c8d0f33746678cd115291a166cd87af1b3919e635486988667259c1998a3e8cef04041724675866219a2338c7a1075a1cc417145cb8742172c0cd466f811a072a335c9b3135e293a334ca9b0629199e1b182c48cc3112c1dc41f78dae28e40fb86df1461158e51c81d1038113160c281830329124e22584d4861f14ec2d842c384de210c51d4259833a0f4a108ca350c462b5430f40b38a3a186a057c6610cc60d5c10c86551852086c2b182c30166084412c80ad84b630245fb8c0b176e09ec0568bb917f2124c5c540ad97222e940578bb9176e2fe45fb8b99173602b42628a30815f2ecc5d08bb1178e2f640578bee85870b0c5e0830f0ccb082c5ea4563861e082c2b18bd917e202cc60546638236314a330cc6718ca1984107cc55041e315a330c6550cbf30941a683550cbb046c6284655867e197432c8bf10caa158c5ed465d980e196432dcbeb17c22f8c6028bf914fa2fda32cc65517ae2f5413d865785722ef232ac2b905862f0a15cc2dd0ca2194c15e82b9041b193c106465384ee2e3a328c5f5173d193e5ae83fd16bd193668d81b51a3919166ac81ad1ab518c63a78d668c5f18bc5188e190546386a317ce19115e386a316c62d147a39f44a98e7a8c5b39ec1908e7c88bf117c75385871d49117e51e845e8c533b1c0e48ec88c333b3c0ee8ed08ac70b0c5e383090bea09645d142c385c2047c13b82c2823f17d45d0411b988e047c623811b1472158c624411f9466312408f8a408c27352c3988d4c8c1b28d44db860b8a4a186a2fcc53b0d9a18f22facb99089e2e6a2f1cbf717f213e40cd45dd9b2a36a46d585db9b3636746c78aa11b0d176629d86cd077d17364db85eb1351172e38787828b93191c1d045bf885e18922dec621146916b63e8842b08450bde72f82f71cc1169651880e1020a135a2ccc5990cae105a2d1c8011475167e30c8a348b33197c1d0459793422bfc4d4458d8da613522b9c5731465161e4e58a34837f28e40bb812d03d606fa2c0c079146115f617682ef033115ee18c8323149915b64578a308ad728c426c80d909a915564018a3a8aa70d8c1ac455191e228f21e4c837079220b22a7ce5f125639822a6c85b10be066a104c36d041223b41634321864229022a5c0ef079d15265208a9f0629151e21584b88a8b1d440cb453394721ac4299445f9d4a3a9c22f89bb1475150e1d0819b0e0a1e022a0c6b10d3114fe429884d033514ce51c855908de1b4c2264531925a24cc527452f883e2682296cc83193114ae21f863a8187030c5184523947215643504521901628ea28fc72f12ca0f1a1f5c837158e20d21e6c3cd07d612da09cc7050272066c221882c8a2f040c07984b68383070451c4515947e277c1d1891915ea2472289c51b0a2106ee74781bb1d21143e5018a1e8a1b2a440e043c981c20f22284ca3903d21082283ce5f1cc2141649c819a893b1cbc4ee849c8a0728c40fc80c48a03031451844e983361c3c40544e7946229ac05f44d3934a2bac4d544d19b7e3752267ce25036e389a265ceb1099513361d0878088af115c75d44cb88ae3ae2133c267147513262ab8537076d131e4eb89cf149d12be104871914790f3607b83cd0335129e2358422893b107c41643cd879a059c3bc448b8bde1442228c9e908a1099e1338a9904d10f3607b83cc88cf156436285c10b7111962e085c5149d0d0e0dd834288c7397c1788e6086870c5c17483290685118651985870b3215ca22fcea506da) (ReplayFast.packedGroup 6 0x25ee148829b09d125e638a88fa92ef07540e78a4c92eb23cc221892486070c0c52649738c76251e321894692df066c2e5870f12d32ad43c04967889e252a4aec511032d252e4a58a3092ab066c1c887231071252e0f880ba928f192452749419bc637d249ec0470de524ee6fa8e04926f11240cb4935844a2902499ca3903e224be09383c092531c8c41b81670f45248e4918391106510860f5842080bf017c52649258742066c39187a292472b1c22188ec923f1c443bf491d9c8a395c73342c38586066248dc7ed0e82115c3b189198ed6132c3b7491785d229320b6c16d0dc52456323819a9217191c23441f383e62932484c1eb1461241e54e82869203155c2ad819691ff32b466148f98efa2bb43bf48f7885a1a5a47ac3fb0a3d23ce46886470c7523c6219880c91df191c221863a91d728c445588ea91db0e440cd8723106d23ae518844b07f61352474c4290d2d239e0418291050d239651c83c1150e1a82274ca3b072e0e4421984e88a93290408c8a41063e1522468c1430335232e51884e30882136a461ca3b0e2a27242aa48bb91220f9421a86b9097122e6358814c86db27341b68a3a81e71b9c07985bc81031aa4291407f80fe02040ca48b78d52221435148b386660cdc3cc48b1830205fc42c48af8d5205362ac86a2828f28cc0a38a7f0299229e199832f0f31228e1ed8258913f159c2b28196913304540ca48858ac2157c0cb488187ba0962289c55f0a2521ee0cd83a10e4a1e8a43ac6ef02b21542438c8bf1182065a437c70b0e0521b6093811114661aa42ae865890d710fc32388658c7e2b6c31d486386da0d8c4d345878106161a430c17701c5217e493819a8a83049c0888a330aba150242ec18102fe065207dc0fb0de9161e0f481d1021e072a1b6c58706da28f242dc4810d2d0a6e14d889314752166114822b0329215e46188c5032d21562f58a349087230c41ac7290e051aee51c85590d521a7a1d8c88503921aec1d8482b9c7e3952414ce3f1ca118c67198e110c6120966f78dfe903f37246f0481d9b92376a40dcda11b6d20666bb8d8a8c9b35dc6c8436586ca1932405ccd519d5202666a8cf0900f32a465f48059952331234dc69b193118b63168c729003316c63947fd8c5a31b23fccc5b18d91fd63f887618ec233023f8c7f10e8f1d1c65547f18d361d163a28c9a8d3719e41a7c34f190919e63168341868231ba13ec19f002200bc13e462d88be046e08d8c5c8257049c51c8111025619e451942a5915a0a9203ec19f00fa012c0bc8044894f05bc34d448b8aca23040d285370a3a122a1cac7db0852067c2fd8447094d07fe35d81c9111e255c4e38a1680bb07fc02e4371872a0dc215cc2b90ee518a615c833997ce0ce43168bfe88bf0ae4192c3250c522fa20ddc1bb08bd1d0e3a1845e8ecb06ec3b247ed8e861d923f5ce5b1cd91fa672e8e6a8fcf396c73547e59c72392a3f1ce391c911f7e70486448f9b37a46fd47c99bce37ea3dfcde91bf11ef66f38df88f7736fc6eb47b79b2e36b23d8cd991b591e966cc8dae8f37184c6c1429599ee0a523cbccf905291e2e6668ce08f13332c6704785999a338a3bccca1196902be0578c908eef02bc647477397ce0c9215cc77105722efa3b8cbbb17a50e0e75f83828edf3af41c1476d9d7e3b0a3b5cebd1d85195632a8c768caf195463a40af8caa02bc63d435186a2317a32ac76b0cba0d541a686570caa309a3b5c35118c51d9e1a88c6087073b041c144579d66115a22fcea308bd1d96750845e8db33a7c36c47639d3a1b620ddce7903751d0e73b81ba8e8339cc3a1473f9ce21d02322ce170e7d18be70a8644899f384c267862f1c3d133e2678e2a8c27351c30946899a8a1a22327cd410c9d193669e864c852b342c14a43739a120dca1b3cd0506cd0d9668083648ec3329c3a3cc970e8b32041a7cc6b0683046c62c432597fa0ce208dc62d02360d3c1a08c1f17f60c9208dc11b189518b65f2862997762f3a13ccb4f04f118665a6827887070e0c30c86291d99186630c8ed487070e0c31686291d9518b630c8ed2837706ec746862d1d0506ee0dd8e968e871d0c745862d1d011d0e0dd8e948e831d04744862d1cfd1d060dd8e928e7f1cfc3178e228e7f133c71746458c8a18bc7104645899e38b2318c6310c5e3872318c4cf1c51184e31886450c26355a322c6451ac918c63188d708d131a2439f86131aa91cfe3228d628d1318c46b7464f8c9e1a243098d528d1319146b0464f8c6235b2326c64d0c9e184c6a8464f8c8a357a326c6311ad50a5614a864d0d123462326c64d1a4d0dce1b9864f0d12345a327c64d1a490d9e1b3864f0d123452327c64d1a450d961b2864f0d12344a327c64d1a410d461a283530cae0d1e6118346868b046c62743398c9e0d441a283391841193e08d8c4c84f30b4436486cb057609e415bc2b70c9d14a62948a348e7b3a141998e868273231428e85f70a2104ce099813881c7069409180fb01c515b651c81190ac50a8e39e82a30ad91cf643282868c47069407480e28b5b067c03980570089152e0cf85ac8a8f02340bb81eb025a072a289c1a50a25143e51e82ef0a9503f60d2812101fa038a0eec1dd0a1d0e3e23a8546850b07ac14240c5834a0e3a016cbf909d62fda012ca31005a00940624621946a188c560862089cf))) (q (q (ReplayFast.packedGroup 6 0x37ac1398dec81a72fe45fb80d3005a28c249dcde312762a02550c4630a0e28fa412cd9b15423672318c8250c612cbe51c85590d9a1a7a2a2c7530a89229645283fb0f392cb651c83a715961a7a595c63b15ae18e21b6c36d14692ca62f4844911d12c9e51881eb01812c9623b84290bd22c7208bc113022e0652571c38711ed167e571859e964732e435e8cc319b1291e51983e5148d2c860488858923b2a1c53d891c80870b7c02182e4963f112430283b8963b1f5c224869685e7032c06682f3071927ee18d89fa8d0f337c3438cb919852c6e0e38a7107810bf61fc855b02e70f6412c417185fa2932078c17102e6293203ac0f10a4e28ca039c07300ea065258cc2f1147e141258bca7b1c892c56218819a962728fc19882de962328fc19882e48283050422e4b0f889e20b2076ca3501d203b451986a90dcd2c3644e882c960b14f437a4b018c022bfe4f089ac94cf28ec1358a6704c92bd6035806715ea28e257ec6cf0c691c6651f873315b21c6257bc6ab086a12e257ac6a9110a1a62578c5f3137226b2572c60113be26b2570c0ed01d228cc51a86a90be62b7e4dc86e695b71bd416982ca95a71cb43814ac3936e26b2560c89d0a3d2afe4b282b48ea3065c1d1872d0ea21c0a21cc43914712af60fb863c8a531c9c41844398d9a1aea01ac2a9006a02ea078c0f10a5228f205cc0b9027610e255bc2910472241a557c9df134105d651c808312f505be63e8c7f02de05d40cc4aad89c6066a555c0cb019a2932554c4850ac20fdc440490b9216066a553c85710dd2a964468895149d28861c287770e051bee51d8a210df5246e23786588c33186448d4a9d8c321d0a516ca2d0fbd18c67188a2d0c612a6e30c873e952f28b42674767945e1d9a1b2c99306c92a4e4c9864e9523264c344465793261e6a316ca2f0cad0d46517835084f309e4517862c8cab28bc32a47f5945e09e43fa47fd84f228bc3fe469b945e09e434d4679945e09e433c445f945e09e422f42b9945e09e415c47f1945e09e43f88cc4951702bc3bc47ed8c321fb20ddc61903751d9630c8764950f18643a047e59c621f92542ce310fc52a06516862e8c8b28b4705864494fb38c471a4a7b9c6238da38bc47508f2065a1c2c717095e28ea0fdc385065a0a840fd82f894f303fc37a4125947a06642be8205058d00ae045802b029504860908125032929d62ae8a3302322902539ca3b032e1f44384855494df04b4097819494db28d42f28647042129ae39589ce94d31bec57686f88fa31f3c3e8819694c7277c2d2c9b50b49297e518807901812976519873915a615ca52dc3fb12ca1e6252bc60113c2268252ac9e114a7110c4184a5193be14ec31e4a4b976e11cc5dc4a499472049c0f481c6948f1ae42b849459cbe25147304a4584f228bc33c8a438b8e14b243cc89d10f128a622b8763099628a2513c63715c618d23bbc7490e9a065a2f6c5ed146902be5178777148631a451b8a27015d290e32b80ae946f05ac62a4a2f983628bc60d8c1d146e0a3451a4a3781e228ca517ca3d0a52307230cc73d148109e613c83e70c31264e4c88993147528b670788971c1928a67628382944f0d4432a4a25947201dc0f889bc9447171c62b498f9336263c3804945928a066a390ca350c8e1afc06b863a8dfb1c14390870282a7054c37e413f82ae04fc41b414182ce050441b4a21957e148250fca3109c610fc26d4a1d8f021e0c1f38a050115286e3978920940b254c5024a13946625442928414940b0c8451e49ff8efa05543bd49f194721b0435c81c3021e28ca4bfca31089610ea0a9c1530e0113be1ad835889db13bc2768a4e92f728e40e881190385247e1d0891f033525be1d0896e92d30e840cd87110f05169645e89a4820728e40418103050e1692479c9690f05169651a897a820729041128a4111e625fc4568a35020626e451d85a51472020c0df807d10b1169651883fb14620eec2d28441137720cc4f04103947228d45208083115a15b45198103025a216445689ff077626ec4f84103946628e41e081eb14620fec08183ba94030dfc1ac407d80ae01f249ec053127927fe55d83fb124a28c44ddc9bb009616b24f8ca3107f622b4081c9f1020618724fdc317149924be51c81e9125d25fe5208225115a27844bf89f987421174391819a8207036c08184d6925320b4494883701c2066a4fac9e1089620b24f9ce671cd2118c7268e5293e303ac06b84d693db394c73149eb85d60da61b4839293c728d432384330c3918a61b5839a8c3b28d430e8ad10c3d14ae1d085c90a550ae615c820b0c5127666bd8d8e82d731f40b58c7e93af390472949d58ed61dba4e9cca5195927460f881c28a9b37ac2a68dec939f1c24381497b852228ec4dc897a939b078c0fa82ea91e723cc49a49cb82ee05e40ca49c583c6070a4e0c8d90dcd26fe3ce8af30f3d26f651c81d1021e070a479ca39148223cc4bac177122f05e442c48f3947225d451a89e11372245c51d8abb11ce22b44de88f292eb278451c8083146a25ec14388ad11e625d42218abb077526f622183ba937728ec274839108662bb437d499f9b8a373248dca3f1c9e118c3f38e571cce246a4c9cd37095e34e24c8cd370e2e34e24bfc4431066041c31d491793c226e451d8975115a239a175c2eb122d25f641b80e11059) (ReplayFast.packedGroup 6 0x312e3018a298a6a1442164c2cd05920db45144c499472023449945a38e2a168a529c84114a5029e2ff80a6988f28d44e48c458a4a167a621c08d084124e649c8706988311f42388421146120d66348834987b10d44e480b292170e444854b6988f21c5c1c3870c814f11245b4408b8152029c04548358ffa30f2386c70d1069230e21a88c2987f224438a877a986b06ec36c8c34987b14b4511867898771c542aa4899947a1c4c44c4ab98e1a210a50fc09b155a137c55c8a1e983f26e451a44ef983e066a1bbc37709dd30e63cf8ab90f45228e1fb88a28f671ecc0cd49c5947207344e24c338e5e30ca61bc5310e0d30d661684cb13a930ce455844b13d22d9a5c4ca3f1c9a394c5c447638ec6132a1adc35b06be293260bc36d13920b1260ac72908b919e6607808f0cf12916607808f1489186660b86189037305440d47bb982a1eea618cc1509a109e604782788feb023c60787f48ffb023c3fe469b811e303c34d42b9811e0ae2296cc0f0a591fc6607808f0fe12a2e6078a8a815f303c0578c2f994232da616cc1708ad132e60b84ca985730546dd4c25981e327a611cc0f1939308660a8dbc918722444614c1f8e4a21ec55c879e970b08445c24c1d834a0e623c8c71716511e3e3c7879107220faa60dc72f0e6516662cc83a0983311cc046869c970b187c310836d170928a603a86e6919728c423788ab1196066a02fc2c900be0b1403182c88ecb305c3b28a288b0f272c2c34b3b97be2d6a0dac1b51499202628e8b3a8583202453d42bf857e0b041314825904a361a60bcead13de3aba60acdb1182a36c43e38db2982b28ec11c8db28d0f332434346dd913e1b4c35144c1897a2acc260441b8dba106a609c41b0c3d304607480fa981f324c2f68c94981b1c945fe4c058346066248ecdf512392ffe58b8e568eab1d543ab8196913328f449386ec9017047444c436590160d9217ec47b0eae0bf25fec3f90f3d2fee392879e97eb28e40f5808d11c92ee622780ba976f28e4046892e88bf117c047cbb71772292c0478a3097df2d746c94be99476224421a85a2923b2d1448e4be5852201e41434bdf8bde17c40cb445f88be0ae45eec02d17c51d663ac875d09712f3e091812907312f261fc8bc8979728f40cc8205007d2f2623d88a2976328e43558144975f28e42f98144975b29ec66c8cee975729f47204147839a051a5d4c6bf03352e9607482c48077098c01d826a973728ec21a8b9a952303fc3114a7b94f62a421b2ca7b06c92e8653d83728f2f29ec3cb4b9f94f60a525ceca3d06c60b325cdca3b137215522fbca35086a17da1b0c08d08e623aa0b2c35d06c205925ccc53502712bfe3ea8afe972f281418f89ff17270f945194b8f93721f0c4d24b8d940e1f544d049d399ba1a1c35e89d2957b070c2868abc97170c8446a82c4960f0fd45b74a7193d211245b34a4994722924538892e91d723ac36d8a30959f28fc3808b070e6902062f28a390d9a10e456780809713398c732854f1c7a20a25c3c739156b2ad42bb4b85858a01d603a8a348bf728d421685fb0dcd2dae35386b3149d2c5658a8a3a897f12fc25b848d0d821a8258acb15072d146e034806d0aae146c29a8b6a95cb281c5724b83947e04045894b818a7214425bfc90911c92df63ee89a096f70db41b189a894f733f43608cfa8cab29ec32a8b79951e31c232ac65519152a3e63e8c7f151e31a25bbca35136e1b9a5b7c47911452dae42b895c96cb28d42f989b9086a01d435586e68dc728f429285518e2a1b8c58385508ddf1b3436d8b6514710ed651f837f076901ce039827c890328f439b8aef0ddd05a62408485032d05960b4816514992da6215869696cf20b457d882e96cb023451845f7946a26e435c85f7168d2d8e62b8b571466321c644816b18d21fe2286ca390a1a070a210c42114712d864ef85eb122a18f254ac1f703d218ea22cc84708b129de1c8819b0e4e20da3c5ca31115625fa0e3ca39038229dc0e347858f161e146678cd1198e2a5465c4b3b947a26dc2a844bb946a26dc07940eb897603ac25c4a9394622f8452582b88fcb2cec51e46458c8a1f92542c64515092a461b38a928c5b18b46454a7b8caa32323f2ca7b0fc9264e53d8e468c272a444c986131b092d7e5488d8096bb2a446bf4a819c0e2a02049c091012511ce047847314611236047848d14611b063608a3495c701b45714aa780de2a9a5a4c8911691246e51c86d3123529ae3a48a6a93e31aac4f84b5b810228e2421c7d91085216e2f8842d10b519de1108a4086df28fc1bf867684fb003413e42f786da0dba0b8ce5f1cc20bdc0b84b1b963628e2534ca6914752d662f785190abe14425abc76710010156518805501812d560fb81eb144d26ae4ee89aa96a722b4455889d146202341434b519372269a5a5c9e1134d021604286f2969310d438a89c910192d1e28c86e68b4b1f0c4ee85a4968b38145404b4383ee0f025a0c535167d26ee3e189ba8127024c0ca4b3f8a3a144259ec1f711c92cee16382cd00ea0c842b84b3982f6280259bc5eb15fd167e51a859f0dcd299604886f2811302140448194818728c40608a65018528b65168a84966b153c51f46798cf21a6c598c52d02d631a2558cb310d5e28ea54bcdf114fb29f47008a96897f12f455884be966717fc2fe81969663)) (q (ReplayFast.packedGroup 6 0x18de31b863915d1348636784929a3f0e8c5694d1d8e6220b268dc123032934562f986a91a29346651a8a53054a0e1a681cca3195a340c51a4d17918e29aa585c9a71616268a02aca31018e015268ac699159a1a7a466ccd9174116fe7308945119a191c2df4d13913e342a67ccb5d19f1294e23c8a529773117c5dc414f829e0aa25f4c33314812bee57d8be882eb08ac0ba4d119b521eea60bc3650d7a28d25dccb571981054e51f853b0c6a054c31e4b9b9b0e1a14637415381b6054a5c2c28b053a0a1a591c82312492c8644883db08b51bbe0fb86ef11c92af66568b229217112c419478f8c0226922d8c5eb171d106e38b8bb082a7054c0cd433791222e6a197c9fd0d5a1a7a0aac83315e620c202fca330f1e28f4197811100be32142d88a391642142202fc32f06620cdc199805f147e28e451a843511221d3c114822b098a31244dc8a3102aa242a02fc32f066e28cc3c78a3d063e017c51a843506621d3c51f83330d5617945c286470b9213bc518841b0e5e26fc3d18229010e0ff445688a382ba2ee40a5441b947a0c7c51a85e5086a1aac5c28891034a03a41628c1706c62af411d87090e2e106a2b1c44f0185043e262810e82eb08a42b1405f865e28cc3c7815d02ea057c0ae8331147e0cdc19a832b147a0c7c51a88f506be28c403c805f0a02113c0a58c8500ae2162197ca330f1e28f418f8a35065e228c51c822b045213144dc8119086a152451f88f514623442451ca330f1e16c651a89b90b6228d468445b1947a0c7c1b188a2865f28cc3c78d13147a0c7c1998a35065e26e42d84d13947a0c7c51c82290456131408c8a3d146a26e421a876d1a23071c360859f00ea0b141b18d088b6328d43558435147a179405386bf059216c41788c968ac728e4262856291eb22ac47a4d0f9392316a52dc72f1156296a686c2c10d79342e1fc8b6e98b710cc62d4d09912213a23c7ca35169116c636687490eee227c29a85b10f1d2a066f88a80821f01dc0874d0796be364a563c1810b5923c642088f092bb227c4ae463f958e18fa218c43110822032682c8bf18d5340e4028cd29a03227c0cb83f90d9a0c3a60dc5e5122a18923b7ca3f13ba306a3b5c76b0edd2b3e51f853b159d30f651c85e50d9a1962608c0890dc12bde591876494a722441ed8af6854f2bcc52942a5946a17bc3558c3c80bb0a9402e82a692371aac48d410f83a2043c6084cff85721fe267ccd9319ef36a45e44cf59bb22072485c4351462112c556890a9913015c379478b90be286a337c4c50cdd1db651883fb0db61e2a1c1ce431ca639a454381bb0eda0e0c6548a9b1cc639942318e3b105130ee6b98c3a80bf017c51e4acf947e27a43978ace988337946fa4c3b8c9a30b63428c2a8997398c26548a396ca0b12053c475014d129e2538c7c887f10fc51840738022004c03947978e9a11b4451451b812e180c28d46138f2e184a5cfcb9f0c25195e3cb865698432e7c32b476d985a1db23b5cc2d0ed51eee61087ba984730846e94bc998423742316c62d1849195632a8c24974333d45d04b979912308a3f2ca7f0fc91a7634e8a38960f30ec51d470d8f821c32246c48d18811d4e3a98bc895c7159c5834aa9863a2e5a553c06715c528860378097144123060358aa68bcf23042f348c3918628ea040c081147117f63a68aa88a2717f446085390a25084e3988212923b378c48e4305860a0c1c1c64a5f95560a7452f435b846a2f9202fc0cb019a2aac02f835b060a29fa2ffc5ff08921b342284907846a0a4448349399272066a57ec44b15f933c622488f6996f32dc72f430d945a37d41864ced99ca1d920a5c9e90d9a052a629c6cd0bca1a8a4f2c9e518a533ae66c82c099d337646ef47138722217c389819a99c714dc09c452993d224541c8852896930e445a44ce18a5a201266dccdb147130d65438a9b1869337e54384ca99b705ec5fa47138e4e1c4c3834a6193d2112c36d814b8a76289a0a4c14b14c205225b1cb631845335e0fb869e99ab1b345964619962e1862669c6bd19b12a4e549845f187328945e649d5985a275206acbf901aa2fda265c1bb153630b436c876d09960e0a53fca3d059a29fc1634abd86da0d8c2aa435f864e0d7c55e4c1183e2072a55ec29303b60e6a086c10d1821017e51e80cb019a017c1c647258e1e1e9c3c04167957a1b0430f41558e4a30e40b38155101932160868c8499a307e405d4ccf9326395a59fc1cd0395179e2f38b3e8f67366c6ce87b280bf03bc02f45639472020c2b14ccd9b1e30aa665ccf317411a762f286ab0d3933066438c228227044c54844a7894e31fa615cda5185532f63fc852c997722442e54cb78616398265ac52d195d287e2968806887f10fc50f49d593aa32ae54d8ca98db2132a653cddf194336946158dcc987726d461d44c7898e26b264dc16f0356066a53dc1ad0bc51d966778a7a861b2d143f38b171cae399c54387648127024c0e5430b86160c340cc4c97872224940cd83a115e6324e3878706967f14e459f4c8582fe3042641c6a91469270e4e389c3149d32060cb885b888e216a637c819103531ae3848ad298bb179c2f4819698b72104534460b946a27243054041878201040e04c5983ca02ea629c6d50dd12cbe51c8601165d314629e83c2989f28c4455844b09b531360f5808d0781) (ReplayFast.packedGroup 6 0x1a2c3a78221171a0e6442c846f1462015c379822f08f228d44db86e70a3a1c5c685841e971b28d40d280e3190a1c5c03a8a3d0e1626dc07986e707422dee24b84990f0129b651a842f14d9245e2378039122e2c0e0c2818310b1245e24789e9023228c40f8847908ea245c397831f16062b9e29c8ae6960719fc4f4868b08fe00e408c8a3511de08941d08aaf8e5e1d3c18f81cb039a074c34a8197160628ec5bd823506b2107c5618a21059a018418a8be9155d2b9e5cd831517d21c02557c32b066a1e8c526828916a5245e4f4868b0cfe046451a88ef0d2211e423a8a3d0bce065c3a782210742165e3858ab3140a2e6c56740398072123e46488c70e2d00e601c846f146100e630b80390a8e11fc08c81e90396245a01cc47f0c2e28d45738a3d063e123c34586730cfe1a540e981cd035e11bc23c84750b2e27744d5841f14762df40d282250e5e1d3c42c8aaf0e5e069451e89dd16f607a43a7827510b2015c0a88085164e00841fe822f0072094c01f89650e021e643cf810911520eba557c057010a0a1c5a9822f05420a744b286e90f460ebc03a81091ad60ad230bca350d2219fc3458695155e277c4d484790c2e107a5c0c6230329185e29c8b810c2e18f2573c8bd0d161a5451a89b71345123e345848f09220e8c5c649cf8eee273a249ca3103ee124a4d5c9dd13562b9c4d04cf594fa33d46f94b1b8bda2c6a3abca39139629223a9c75312ca227452087570e5e02c411287989b0b0fe428f4d7d8d8611626bcc5f3146926ee2b08880854f110c42089e10f860a9c4dd4d5f956610bc1d04d55947a06642be8d7c9a8314f40808634845b0f9c11687809a7728cc44285709a5b1b342914d27947a0c7c2874d2191d2065a559cab30f05058e51980ef02c60522522c45f1b0919e652286791465347e19682ea9a2f0f9435884c292130ff41fd890901752a3636086ab038118b63168c7d0caa0d44451cc5718aa2a3463f415f82be228a689c0671a25337e6968a3480d301a466f4a1d91e6287214fc29f115a1cbc1e347f19abe28e234dc69b0fe1335e0348cd6961f1a6c5874d159a8228e2687c06f1a3d106e20d8a388b0322742c04d0b917e34ea303c8bf0c0d341668a8a38999334845184c6b9a4e28e22b3c5671a15246e48d8a3898b71f1467847c18f8234125c4cc5b14750cbe1978a38866f0cdc51d49e59a1e28ea4b1c96313c90e0e1c18b88962b026c58a4b038f8231aa566c17f14f1268e4d48b03134508f611e8d54818b159406241db83b6332231fc63f0c79216e5668a308f9f1f3c68b40a78f8a029a30cc7c510b50a8e44b82a28a5f35e46f5401f80d6025c4ee852e802b006400a816e8037007c00d816e898f28f471e8618887b19ac2634425884a10f26c4c6af1b8a20726c2c8351979360e4ee88369ac728e42f9841a95070bc46b142e7947e0b9c54182e291671cbc4594d81851e0a241754581915a22ac2c082869afb081453f4d799bda2ac416144dd94622ab40cd844109b935de51883f5090a16326bac5f3136e26a2470c06919be14dc4708a1a9acb359451a4d7193961b82126c24d049e0b326b7c60303ee07ac29a83b89adb28cc28c8a469ad728f417583ce9ad328ec148804b04c52c8e2218b2295672acc3bf4d67888620ba6b2c42f0d7d358e03a83ce9ac301445324d5f83d6272c1e04d5d93d2110c5b34d5b940e1f5452bcb4b1612295a6acc5f31aaf26dc4d244bb946a17cc51a85250d5212ea6aac04b158d354e44e89dd0e5e1f544be478f93be1e3a432c9470bca21926a8cce91bed07ce0f98a349a9f28e42378bb096c733042e38b629a9b04642b48a38997b31a45198c550b8e32f2569c84910a2293a303c70b15a5031630380c4961f1fc43b24ae9947e06642be8ae88a032c3c2804d4b9be629f2561c5f315852b7e56f8a348ea31f543a84d25928e34926a4ca3d063e2e965d28a3c9a8f26dc42b89ac99bf14dc4ae4b899c9a390c7298b891cd2337a6a2c0f3033517ee51a89c90bf6215a664c299064d274e6568cc913a52b3e51f8965159d311651a86b91889350e21a889110191fc622f876718e2330465787f119a7334c51a4d41913e335269fc229148134f62f886968863224421840e181ae03845344d2d8fea343241cc8ab088220e2668c07501e50546518805719a105260a48a32829f05440a7438f91220e3a5cdca4106620c525b5cd73173510f621e8696956b28cc23285591a5a2dac55a4d2d946615642328d2c9a771cac437490b9142242a0b7c16f0b8e28ca557c601155d2e364ee8b8c8c53290419a8314864f0c9c3144d39846a2df269bc31f148134963358d248dc71b8c51e4d35912234ce1f284b6936b26d442b89a28b2f0e8c2cb4cd787462e024a5c94b19ad19be0f8866e9a63050c48a42f998621ef20fec1fd05f1182e1bc8aaa83e710b430541e183c207ca697c9b909d134b65b587388dc727243714d2b92ee072a5d5cdf1175627b25acc53916b11b8e51e89510dc5165e4ee8596959b137456684d69a5322441f2845a969718045a54b11947e0404588458b8b1615ca5a8c5f316a10c366bd85dd1b2a2f243d28de30f761f341864cd799ae02ea693c6b108de11324f6ca3f1c9e118c4f64d25837a293a640c3871901346e0948d1a859701d41654d239cde2a1a574c0f91621)))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c5b34205946a26e421a861e829707dc36681c28077281401acbe90629009623c814b0d161a54012802b94ae034410a8a34804b00ac51f80250d1619cc51e831f0a1e0b6c0158a3f147a08943b6846f02321adc18f847f035600ec54c874f124a0e8445689bf04560ff401a81b303ea078c12b8a3d063e0a3c1448253154635ac074820484af2d4c11980e9059100ee0d5802b147e28f4112876d08de046435b831f08fe00ec147828915461d3c49283a1115a26fc1fe8035036607d40f189cd1ad629fc0748257040900ee51e8a350356046411286b702961a5401d87dd16a61d3c492403b947a0c7c4f08d9116a22e94031803a85b715f45e58199079e0db40d68cd103350b2656d8314840b358442c4153947a081417682c8829711e40158a3f02a605ec1bf814b05831a2c3488695046a28d459c855306da28f45a0841f1601054e23a814b0d161a440a9822504420b04167cb4114690b0634586730cfe1c5c3bb87290e1621bc51a8a6d07420a96559845d1292253c454889b104620844b9422d91de0e820a9c02b147e28f41b18025063e365c0d5847f023211bc1128a31046a1adc3a78925074222b45a989bf045208ac147828907fa131401a855303ea078c1ba8a4d06520c520a5cb0308de28c40158a3f08f211d4112802510ae08d408c8a3d063e0d8c2a986b71b2e1d3c0d58d3f062a249411582cf05b22d4c5ce8b8104a635820a3cd8b010b2bbc4698b7b0dcd016646b89c080571a2c34a847908ea259401589dd0746007c23c847502321a54345802b005308a411583a313ba34e426280590052122c51a4059947a0c7c2a982db0629007e00f89a3032e01a429b88e100ea286c51e831f086d00ae23a847900b222b4015405988fa08ac114872f12ca11bc518847508f21a2c23f867f0d2a04644ee83a3078634e40a987190a6e0a1c4e586e10e2e00a420f828f0512073400f8a3d10c628842a98a7f06ee0df4181402b8e5e25944ee83a307861c6429b8da0804b02140158a3d023208ac0128dc504522d9418f874f08ea11e411a84c5079e154c02c8717034a14d442c81471a8d021611580251b8a1a543e189e116a228d202cc7cf147e00e61678314805708ac0128dc508f200e43a7822b004a371423a84790d161a5402c8147005501663a7822b004a371423a8479147e21c41528b68807321640d28a35070e2d22015c7c31369009633b8059004a28d41128859034a1c5c3948039063e03a41e78119062a34fc3a786b708ea11e4345867f0d2a107c04289e11b221734477819b074222a458c870515661c1c6878817109628fc31d8adb0c8606bc0158a1d129a2a92042c0e90232272c53c8c511701016651e8025007300a40d28858805311d423c8d98804b367c3a7847f044a11bc518847508f21a2c339867f0d2a04640a389e1004a0db45a589a9083e215c29a8a3d0d6e28d46b28925164622b45138b55101d00963a7814708fa11fc1108d73046e004c112846f146211d423c80390d1619cc33f86950232009423a84790d2a0c7c51e822c804b27841168a3d0d6e28d40128c690c5a02bc2378be305721d9c6388b6319661e1465189d30cae28f451a84631c7a08dc51880d508fe0a44147828904ea2f3441a8d0317422d7401486bd1d3211f46fe846f14621a542278057029632e46ec86df1c9e201c1608e6f061900a601089cd14fe06cc02c402596a60a1c150829d0b9a272c02b8a3103d6009451e8a350026004400c8017023202141178c110052074c0e683431ad60bac5268075049a0de41c9873a9b331ddc38b841f1b31368620f83c89b3f28fc23a84790a76351e51f88df92ca0f0a407c05700410e4e32583928b9b23bc492422d93c2215c2e68a34828f11e43488147063e28f44f08d471b3e107a0a3c013098a088411b822508f21a2c339867f028e203c500841f0a6a0ee42218823104e237a0a3c237044a1a2c23f867f0232278418a8be9065a0ca40a389e11a8d051e51e83630aa6280451a8375059e23bc53f83a1124a0e145a982a311e60a3c144822d149a03c40a34d9f973228d246fc3a108b9203e1b683631aca28d451e83a10336362c39187111292253c22e88a91136203c4a3870711be16f26a3c47508f21a2c34a8d471469366639488c080b3094c0424039823200e451f805906dd365e2878d549b230db41b18b4a8e4308ac0874059947a0bdc24689e1007228fc4c2811904421d3c48b80590e4112364f0848d136e28d2390c68b0ce619fc39083a11b172acc5c6c7110335245e5028b9a891b1a2c34a89a90fb2231438b437195de1e0217bc47508f228f434a8857146a26dc59b405992ea01643458695146a11e423a82f7007228fc08c836f863e2e6a17bca3d042b26dc42b89a280c708ac11940598d1619cc51a8059046a090451d843513721b9c03a80e310b1016601c8a3f08fe11bc5188119091a07ec0f481cb039a074c198810106fe010c1b78b13044a2ce403182f7053a01641438057045208ac14482131702085217bc1190af62e6a10ac2f706e2085201cc68b0ce611fc08c8039122e07a40bd81cb03a60734237848d14621d3c1158221171a21641cc805700b2362c51e831f06ee0c5419583351499145e28b854280b328c414e828700b22c9a6c6c29d05120a1a6c5c6730072245c23f817b0456) (ReplayFast.packedGroup 6 0x305a0c8ce3d0f7e28b449d84c6831f1ea427b81b683172e1c51940ed908203640aa400d94820032008c77d07420f3441880d901ae12da006c00d0d06277423a847907461a3c008841f135a0db40cb87770e5e23044d4853b147a1cbc2ac856914660c7c30840118aca0036520847508f208ac008800d1469038629b8abe802308d41cc8a3b034a1f02006ca4108ea11e40068999132e19f43a783a313ba038400689971302062c52088b108fe11d423c846f146200344cc8997002228f44c0822904562b2c1b18a0101da08a411581a5032a015c379822f0dce042446f40ed832e26a428880ed032a015c3798d65163208bc28a86270c3d062e51d8d08826710d41cb40e191de04cc0c580110e9e0e8c0708197031d062e0c5818f8dfa066a0c5c1970a72237a099c9dd0cfa26644778997130211e423a8a3b0f9e10d40cb8a6916a214e440b83be81c328f41d1853916b228cc18f896501c103b623c874f001a265c5208221135222c451e8999130211d41d18acb1a9228cc1f2813300ea03b407984990a8504ce30782c480231d3c3038ce3032d003623c89dd001a28d43d88ce3083d00366bc8a41045208ac00684c519a900364ee81dd08f21d3c23a8489032e1c3420f8a4113520e8c37e89ad002208d451e83630aa628d44d789b3026626cc4d78a41147a0034110874f126a1cbc56589dd08fe0c7c5028a3307ca15cc2e0849109d2066a099c2c5059a01d416b81330316063c0c886c300e6009455a41338a0210f444d81328c1f0c445828abe8a2329fc5c987e483bb258436888a903b914064ad89310edd13a61e68a5489231cbc44682a3125225841d94489802211e423a89dd146a28f439783a30a722d645198d3712ca038438043b3882e293c4ad87a2802311e423a8a3b074600421c9c8b11401038651e872f0746286c1788b4080e7261c4c08b2c801b259423f8a410e5e003403989dd0e9e038400687cf0e2d038651d8291046a16044be8225124902e6641807515c226d451a860f0c4101ce3ee87d507261f0c05c841f1476029414885810f3100360d28a41001a2162009c2a9115a1402006c74f1482004c120800d14761f0c23f8225146a26e46c282a309d1004e120800d08fe004c4c08073054628ec3e184e9146901ce0098981001a28ec3e183b301c22c3449a4013833e0e8c0068a3b00231f0c4ee8af1146900363a78907113a1cbc483819f09220e8c3ea8489146208f4572836d0c02281c0068011005e004c4ee882d1b06113c3fb8073098a28d4288819f0ea20e146b445118a721b3428885f8920f0034008802f08fe241c14885811886110c5864c43988628c411e85d89887296c5204c11851e0a1a346c0d301aa1a342f14b81912e21a4143437187420dc44b4445b940a0c7c5c9845a8c2328f401a86108d3f27ec18a461192421c0417882cc8a23159428886110d3d29ae4b28d0094cb202c5c048bf804e140a3e0c7cf032d014e0248053046e05e453247379472227c48d45a39392168a386c097083e343a2a8c57300ea28141624255863e044418a413b917e1c3409d8a6a80bf04540d2807501d228d43a78551140a1b8c3e0831500be28d44e4873704aa224c3e184e88e6f03a41128737034a0e1c68c82430b02361239bca3500ea224438a89c911e2217c39b88bc80bf017c68983868aa328d44e4855097431d2c49244698866191c420846881d70f94075486b8bca1b3c4354431870e10c25bdc197033e21625b4c569062920d60cb85191069298e2f587c314c52d9e36d85350cc1295e3ed8a568127004c008809296c727746ac4b5592a2247a5a8c74f044a2c325a0c3cf00ea14440cb841f14422cfe1668b2386da0d8c2694b0d92ca21ea580ca4102222e6a549c6550c5a0d443b38c6915263152548c9cb1522065252dc74f044a296a57eca3300d6019c4a883dd1a750ede29a83b695b71f0c5a840ab87221bea011c0c9004602aa56ac3fb0db61382569ca3b183e1be2286c1190a192b2663485c7154520e642088389587078c59f4abd86520cb45264a45948a201a404c809147920963978b0c8f6322f456147a58f4a1ec44128d92956f328c4e9492788be1fe2270c44b1156138216dc22904560b6a376ca3d0e22249c37642db898a33b442e82da954731c466042ed99962e841768ce48ddb1bb451e414d8d9a053254ccc43147129ee44e87291059289e36d844b144d29e66638cdc9453361c3428ccc943b217c4904973955a1aac4b941b59bd637b413681b515a50bd617a8a329143112c4508142939b1aac5364641833624542218640933f1abc4cf49b5946a17cc2de46f19bd609b46f646ed8dda2b5437849a9918e1cac5104973885e13024a7ca33110a25264a88525148d238e425870691c3034c53d816e91af180457e48639466157c6b642fb874626aa17ac3e50ae107ce51a86a903e50bce17982f505f62aaa422c1970eee159a333c38500ea238c3338a3c906b240451441878f32061c3d04821946222ac664463d8c7a036c31a480f9482046435b4727846a154a370c8bb0d7210d45648d34886f28cc1f28a1287371c9c422883687271f0c55b8a3a86fb28fc4f4872f0e690c3651883fb11561b6c22584d6860b13141ac4303860a2aaa176c17b05b728d46518abc859307541cd42578a6a1b3448a863e84a7)) (q (ReplayFast.packedGroup 6 0x15c379822f0982066c27c8aad0a0525ce04d89729677251c31f4b19929a15ca15aca3f12ca0ad446488c710890ad62d382b480bf017c0714b0795b637146188b0695f708d457d4b079d322b6c0c88b059b8a33da57dc36316712bc661587d08767195c3db8c30831f226c0c741bd88521dda0c4c72f076626bc32481bd0a6206246b3819a94f711f453d454394761f0c2a14a7b940e0d2234cc47f06c21a620fec37b054207f2533cdeb04e237b2183cd7b060d238665a88e10e0129561fb8c80939f377c5d547b1996a338202cc05915650c1e3d88306936b26d451946758cea29024dac5251369273645e8d74933b32a47378a9a90cb22a444d8864917f1b4436189c28033006400b8a31071a01e445f49838e92210a1a4c7d506911ba645486e8927731a41b487fd139d19b61b48c6917c22f3401687fd14f5199e49d8a388c0f0dec1ba8a4c8a8734bc51d416394660c7c0b14521891232944e94497939a28d2165c36108fe148a144c2a308b9025e27c842f096d00463a48843002228e451a85f3012e148414483850e0a0b2c51d8363146a125c18f82c50a7e01d4132822f0d561cec083819a892f28cc0cd86a9020a214c07b8a6704d6225c69942cb85121c1439487d914aa066a144c52114760d8c04b8011147228d42f987290fb208843a48089147e1c0c4ca82cb0fb21d243948703132a26342908a3b06c6025c0088a39146a17cc0448a3f0512205c1c988c116561b342e4845b965a16542c989be85131f643a487290e06263414442cb8d56051451a86ab0fb21ca43a48703131a20dc4568983108611fc5c0845b14aa0e842a1819b092e1c1c2cf82f10595148651a87d9083b1c244dc8d430721025e51a87d9046a28ec3848235147626e429040118fb21ca4037809700221f6439489e10e9208d414885810511025e51d8709012e260c20e4521947602aa20eca3b112228ec2908390874f22ac4fa40118fb2157c1b089e10e921ca43ec823500220a8c144c45d12fa0e82008c089147e08d40d4822b15960dd41b18393098a1db41b089e104421f6414487290e92281418f8a33083a0f940084289874e08d43a487290fb2022451f81190d6e2b0c4948961115a2d4c60882890a2f2af418a43a79466107451983e513c21d2442187290fb200444ab860713c21ca43ec8749144226742a18517074d181e16680390e92210c1628075146611144f087290fb22a4c39c85430b8225f452a88a908b1157e51d8709066e28d21d3c44316550b5e51a85f305ad003e007885d01c50d26443855e826307dc36783c081132594395808914722bc446389df0a761804490813114721564519800d146a2ec43e78a3b0e92231c3958981132e19b430386fd0e06351451e831f0ccd04c64ef88c712ca1cac29d892114721b3430087cf147600341d389970c0e288451e836305e22e741638a7f140a01d45238a348113022451888ab07f6259439583c68113022457d853b118e259439589df124205641c28af10f9e1c2c51d8a3d06c60bc45ce8a7f058e281403a8a3513be17ac48a813106fe1c9a098c5f9026228cc0e386c107ca1052044cafb0a76231c4b2872b13be24840ac838515e206a42f68183030a05ec1a4808914de28d43858b61122a28f40a5863905e21b0416380750e76035c0cd4afb8e92183a578c72b118e2b964b2845593be115256fca390be62d6a565c3630609274651c807713a12afe3868a1f01a6129a55ac96517f9210e3858842952715746a68a328ad728c41fd856a952322445834a7b94622f8401689ce906b117c3e9cac918ad0da66348834860f33dc3e985da834f069c183836894f31b0435481c0939f32d45118700936b28cc4a882f4935b15945cc473590b22902282ca3f0e6a141222fc45f19822e5c5478926930f28e404681f1078125e651a8bad0d79258644e8928927700345d7416f86ca05bc50f4931998228dc15c4907883e26aa47dc42908ea12e2427c95112f1212e15c853317c506f60de884f1096066a412c6b9086d1f5e3eb882491bf22745d0423f847e29bc54c48c18d9a18d243cccc31199217e4f7837f1ab10ae615c8cc1172e2a3c67f4835892231c45cb8ac918ae33fa3fac7f514751fde5198c550b8e2ee23fac71513922bec46147e58c8e25a213cc49104f11f4e6d58bc88fa336ac61147bb9b561eea3e0cda918451e965af87a48f632d7c6ca476f96ba1e92316c62d19611d9e3168cb2815f18b405746558caa32c23a8c65519651d3632a80ae8cf319e4402470d8cf2201a380c679195d117e22f8b568d4f117c3b342b985722d5a0afca6102bd15a64a88568822f045c548469b98ba20d204bc097139d1a0e59d8a3884af17bc12b46278d36337a034c09700d118862ac86c50d4e1a8a0c7c88d031d038646480e088b70c7422d45a38b4628ea12ac25514810ede2ab83b68127061404946118fa629ea249c1f10925183e035870c88d3110c23446078e92342a2b3c74d0acd17a62f48c5a8ad715ac0cd4131823204c452345698a4a217c38a89c911f5157e3a588788a7311bc5f14515872a065a288c7db165114363e8878e8a03074428643cd9526339c1e684e999662e7c263cccb156d124615c8766891332e435e8a78887b1794036855f0a32335a1e6c0af077f32cc3c242d7946a10d456f41dd8fea) (ReplayFast.packedGroup 6 0x26645587a080bf0204079822b0452161c3a780a500be17cc2d28a3f04420cc4088832b01321aac61f849f0b5616742264099810202944e480f300be17cc2d282210276026451f833102220cac3a7871500f222b445580c300ae21640d281a0827706bc3988225014a1d3c3d081870e2a10d409d41af810203cc02f80a50be616940888a3f06620884195874f0f861c544e48b8310be23140d0cb21086232ea09dc7a90f8617cc4e483a1072223c44be83cb111e0fa406d86a48133044451f8331062a0c8c18c81fb0c16278a02fc0f30102029411581f900f2089409d813700be21641cc8057158e147c45688ab0b020264060413b8e9e19dc05280f3022228fc18b40f3814a03cc51985250d522bf404085f30b4a17ec51f87c30a4a272442f884e81e702940d0813b01e5068651985250d522bf405281a1010103ce51985250d522bf45ef80f2834314944e48a3f06fe17ec427417d875a16bc3d1416593de347417340a5959e0294110874f06620444523416198ae0ae4072cbe3016b0e5439b40a5947602944f08a330a4a1aa457e864d136e1d3c4fe8a030bca08943eb80b50472356442b844902aa03940be8a6d146614941d089bf0b7a257c4a340e5889228cc29286a90286234421340b594761d3c25d40a5959e0894148823504421d3c2c08081047a07e403c833103fa04041bf89b7014a28cc1158a7b170a2f944588393045203941ae816502c20ff401380b51602147c0d0857b00863012052c95110e502061128081014a0e1c0d78713010202941c381af146228fc198821102220884195874f087d084604080a5070e06bc108438793c22b6a0d7c0a5035e04dc1c38acf02221cbc03c88bd06621d3c48b89650f320a7c44e835b08d2279442084330f8e0a8c2d1446984aa22621c3c1af014a27242f28a330d521494289813b15fa065c1c38449085a189429441af8fea1d3c51f80a5035e04441108317922e11a20d7c0a51392179451986a912a2088426040a5844a029404081af026e28ec11a82910b02147a052c0a5146228fc108811104421d3c48b846f14621b3c62784e30952247a108ca310e9e08842378a3312a228c43678c4f09c612a425589ff0335029651f80810bca1d3c1108229062e1aac5ab85ab014a193448b82110d3a1c844db887314650c5e0408317093611e432642118bca1aac108449b94761b343a78291046a16042f289e111de0eea108c49b09461f9410843178d9a02042f28a3f0e9e08840958331062e08ac11486cd0f8a0204087c10f0d390c5e4f08d7511de0cac35583170742016625880588f8b1794040814d94661aa40a64081810228c452b88ab10d62d42389cc331461020652b80810d9a17944f488ef045a1c4a040c081159d08b64f4822c810328ec1488a570bca02043e287dd0b0218e636689e911de2d42040c08114760a441128a5713d2179411a835b026e1d3c2c0829f075a24442e4863908862d4252bca3f06621d3c4a781110442291e1958a56929f28cc4a885251086291c4a7868f0a2129b604d8427884e306a25dca3309760a442c083ba88d332ec61f84a908d1295e3558a6d062e12cc48f4873988a12c418b4081810208946ad81371581020651f80810cee044448b887310ce0c5a040ca33010228cc35486931369271e2f28b3a89db13b41dd4973910e25a245fc09b077505fe224882c80bf05fc02f48b381c2211243cca3f056a22ca432c9bf0f561ea44e388bf06d5158665c86bd10f1125e23a8aa686d726fc3d5872f078e219422188748657281418a4317892e25a2164c31706560c5214cc31b06d60a64164454b919a1af20b9c56102e5054e0a981988a1b10f44dc854b12e614320f0c1e11a55278e0fd811106622c4418a832305e527366b98d870d0a33e221fc6cf08de10fc65d46a58d4a08422a5ca3f0f9e28c42f984350e2e224468b80cf0186113c2a5888507461ddc4b9c2b516dd022e5b2808a919735ec514471f8f4e1c7c3cf4899947a272444c819a81cb065407280e28fa311bc4b945db8f82176c3e8487587422fec0cd48719b0e1bb668386ec909f25444278a3e90db28ec1c88436909f213c1e282f116211f5e51985590b1e062a3e2c8bd16c51bb63428cf68c9b17cc52b82148ad329040f9c33104a906be4ef89cc81e72724354852503e603cc2b441839ae630ec32687d0812729040c181af024e07c4049873485db1d4455b82ec82c30cc4088816089df0e844b2874f09dd15a643885688d47022449b849c816327a422487d6814b02c405286a28983278c62387fb0b9510de21687c514d10e5e43a8d44826f04dc00642cb9aba0e8209bc2cb0b560ad421b8891148213042f982cb0f8626e44488435026e0e5a260c5e513d221b44778b9b0e9e28142e5443796c217ca165c00d086e16ac2f289e911de28ec15a8a4116c20cc44368315140a1d3c5a883a11566130452085e5046a1aac18f8a3303362aa416582a2898328f45c64437947617cc09bc00d056a040411a85ab0d560ff4520833110da0e4c18a822911620d8c5028a3d117a1bb446581f90982058421b813715992d86520886d0ce92d7e4ee8b8e901b26e43e1880c96bb22f420f8b6296b333844bc4b57952604444da42b5856a2d0623a8510926331c44984aad990a2162260c087046a1aac1fe8859047a))) (q (q (ReplayFast.packedGroup 6 0x181e06386a90bca0034234456383761fac28184631c9904865208123025228c403c80c714760a441198287115a048218dce4109dd04862f28638818f04840638a3b14821f0c4dc8b890e9e0894173c8ab07f60eea172c39103362bb438341939b0e1a143db40c7947e048451d8677018e245c3e189b91712064a063ce4f00be28f451f84631bfa38f40908a3b0d5e29040638dd91b8615a41128d870cee1a146b98c5506a22f8c15c87510976049c6728c210f6e30c43de8a2d0fce048c51880791cde08a442c80570032010c24b80c906a22f8c15c82b38ea22ada064c76b199612144e6891c808704a451f810106620dfc42e8bcf008624f457440c780be28f451f856918aa0d445f182b90ea2122425d8a41024228ec1128d870d5e370c2318e4f1cde37f471e86771ae61a1432b87b718620acc672812717360b24114822b0636328c6568561139a1efc51687e7024e28c403c86af147e118c7278dd912822d145ff8e67150e06ec3b584850f862784153866f0ac6066c0e780cd0192031c0d6860715d10ace6ec8a4100be28f451f8e4f08c637f471e812114761abc6e18569044a361c62a835117c60ae43a8848909760ab633b8d730cae1a143db8c31199627343df8a2d0fce39bc4a08b4517fe399c54381bb0ed632ac4f682999c822a5c6ef8dcd03fb28a46bd830483271d3c65d4121926a290409081fd00be28f451f8569032607864558a330bfa0d8409383fb17360b240f083fb11561b3c4bf41e1845608a44e5874f0532049c51f810105220cc40fd807d10b20694430841f05660b94173867113de0de439887af03c22aac41b829d04da0ab20fec05f147a064c51f8569146607f4305c5591a0917c639489f48327017c51e8a41147e0cc4518812100f207ec0fc810103fa03f62f98569146610e4093807d05322e6c164885902ee03f415982e506f2064c52f81e0824317cc2f889e111ae1b3c4f088ab0e9e04822f8c9e11946361c02f8a3d147e19dc342856918aa0d445f182b90ea2122465c86bd098235cc32b87b7146237640fe85f3146639bc6fe8cad0ac22fbc21c8093160e1b7a2b1c923072222b45798563106117361a8865509761a146b98d8719ca212c61089d30f6e332c61889cd0f7a17264a085ab945a2d142d2c7e717fe168e24b8e670b3b1dac54384848b1b1fec3ff88f28b0f20a4732451593261fa2289c9931cb1140e58b87e889df2c5c72c44ed9bca37da271cde30f9113063a68788815f02bc3c444bb8e9a1e12254c0af0f09126e5458784892f3a643f644859d321d8a0c4c9df0311051e6b2814680cb01944f544818be2125a234cd2d1471115615c88e0888f2a4451d443f989a28e2036c455147d01a6036806882e711e40b944318cda28c2213c3b50cf103860708a3e876b117c38041fd83fa017c51e8a3f0cee15a451982a70e9e22444b741fd80be28f45208a3f0ad228cc19881fd0bfa0ed40938695062a03ec1da874f0d0207f445585f30cc22784090c5a90b9903ee51f812707f608a411589cb020222ac198844b104201f442c81a501f6107c159812087970d446518654876b017c51e81fd062f28fc2b48533146507f66e2805f147a290451f86770d0a35cc6c3856918aa0d443a68a330d5239bc6fe8a3117c60ae46ec87510f0a07f467281270d262adc1158229122e195c65187b7195a30c40498e990dbe0bd60c889cd0ac2272c03e885901f601d417a41fd80be28f451f856918aa0d443a68be305721d443c28dd91b8a290433b86851ae6361c7378dfd18421edc61881fd02ca3a6465189d3199627340c886de83fb371402f8a3d147e118c7278e3d1bfa19dc2b48c5506a22f8c15c87510912332c4e68d870d0a1d343c28d7318421edc6188dd91bc61f3451687e71cde07f402f8a3d0ad2315415c830595ee09f66518cac83fb35ec5148dcd1bbe35445a28b171cae399c54381bb0ed632a454d89ed1c8207a653e8df10dbd024e5208127059208a4115829900f20cc411a836303fa024c1828b8506ea07820b2c23506c60e4a090c16505c901f611b807c804f05ec0f481211a55004e51880c9004e004a108ce67042109e65a28dcd162e377c72b8df11cce29f4108ca871c8206ec4f689d4835f28c428180c307fa0a7a02fc05f1481068613c8cc0827722b444e835a80ff35cc465405f80be28c403f813b044a1cbc3e189dd107213ba09dc07f00be28c40798a3f02220cc419587150e9e2ae42b481a10c320fdc09d8a54834328c430c8715022228fc198832b1572208424281690277215c404407f844a017c03f808191ea28c203fc6ab00fe1d3c421805f146214740b4821107ee145203fc08101e628fc03f805f1462089445585690e9e0cc44db85f3034204ec39882e7170606bc4d1848110be280c4fe893f1286209c276885a827728c43a780990be604ea108c05f104106be4218a31115623140b481af088e16320d7cae310ad068602f83fb146104ee3d389b71a8901fe51f8a3b01020dfc0d08a3f066202041da8731136e03cc088832b0be6017c3a78225108601fc355813a834322c4393418791560f1a03fca31115608a404088b1147628fc03a851d159a216403f819f04fa065c2278d76827728c40c383f7072a04ea0c3c5bd146202642e4413b90ae0e5a079ca33014b156451986a91369) (ReplayFast.packedGroup 6 0x1a14688405f9b8a28ec54b8d4b1bd637b4558881d04de05bc5b5400f801e29ea02aca2d168a140a013c2b9146e0682007ca41001e296c063400f9482089400740138fd6168a007c0c713ba1cbc0908a3103f201e4520805f147a08ac01388ad00aa019c3e189b90026003c519811102c606640d6808b01ae2e240cd408b946628f418f811101161602007c1211462009c45680c7001e277403387c30be62e3c5208221137208ac3a780c3171228c403c81f90e5e27743e18a41044208a43a783a1019a02ec1d0872f007623f417285ca81771e7c1fe80bb089e20c41c840d78492092c6a48232819b23243e78d1b033e2112061c6a9018e26e43e189dd0be61cbc02f8be50492092c11980c3108210cc0aa80db0c3d030e51e83a10b1a2b841638b8b0b961fbc576893880cf009c4568a41045608a4518807900be28f451d8be5046e08cc68d82c901ee290402f8a3d045628ec01388ad14622f9411b82291a360b2411981a5024207e4063872f00f2277411c801300aa1d3c2f980670ad20c7c4b281db01d218a41e7830b06061ccc06184e7118e113c1fe871702e63482033cc5500ce29041d0822b024228c451d8027115a2f9411980cd00ea038c06b818c819b315403386a9018e1d3c1d087d7019903de519831f04aa076c0748629079e04dc0a440d7824228c403c81f9004e22b4063874f01760ff4066c965137d032e720851509de27cc05cc4970b39019e354805f147a0484518807903f2009c4568055018e1cbc00789dd147629045f28239002632dc11482371a3608ac1198ca31bb23714110874f0be639bc6fe8e3d0dbe019c65186df0d5232dc0d285f301ee041c39d861d00ea21842e68e4d0afa0824307871708d1019e0aa844f01b6035c061873b0c3a0334065807506da21842e68e4d03f615f45cd8125058e27ec1228379034d009e0338a33004d019e520805f147a1d3c2b4887904a9009e063843d004e361420f4027818e1cbc4ee8a4112fa2d42007c0c700be28f409080271466003a013ca41146201e40888aad06be259412a82c900ae09040c081af066a0ddc555400f818e10f40068a410112017c51e8121146207e403c874f0452009c456813b14761f0c2f4819713760ff40a880bb10b2113c00785290171009e06389e9004e1f0c49140279482048445882290e9e031c21e800d13d2179402f8a3d0e5e28c403c8a3b046a08f41ad86a3170a0ddc68d82a100ce26ec16485af004e053c4cb8af4829f1ddc49441378606053a090c0c714c2017c51e815f126a04841c3817d146609543a780c7026e2fa44df87a70bca1aac21a8865175105f6520874f0242057c1c38677018e24d439785e50d5207fc4dc8089001a17a445b86c30da21b1c1c883a112de066c5768889186d057e5188a4114760a441128121018e17940be8a3302220a644b2874f0e5e17943d187a9045a0e8436186d102be1ab40c4429991520dac09d8581136608e4585417d824228c451d8a41052208943a780c713d2179416588ad1152226c09d858104722df458589b3135e05f41d08299137e15641fe8a31018e04842f286a900f2252c22785d88597290411280c70d521d3c0af8b50853326cc4ad89050c9a19aa0bec9e90bca191c22188ef0c6e1b0c48284170b4e26fa0afc72f13d2179422188ef105e1b0c368884701ee06244d986be8243031c49a89650e9e05f4397829900be28f40908a331462095403c80c7115a057a14cc2cb0f450486063817d0f9e19b409080c702fa1d3c3e189e90cde22b421e87cf146201e400685e9110a065c44083fd0722181c4b38154824305f42668121148208843e189b917120e84063874f13d219bc456843d0f9e28c403c8299122e1432337c7c313d2248a326c6c3138d1336520822104561d3c0be80c700be28f43978a310bca0a443e18a0313fa133444d813b0b022d7c124824b046619344a68b8b128e02e2326c43d0f9e0a9c3e189e90c99133621e87cf054e29c46c181970fde1fcc1ee84cc8cdb1a3c2f488848c9b0e8414cc39111f205541ee893682fb048449a89fd140628ec063864d024227f45018a3b02fa0dac336417d8ab237f451d8dd900be29040638121126a280c4fe874f04421b7c6e28be30922315415c875109120a646518cad0ac227344a08b450bca27a434088ef045a38f46c386851ae632e435e84c10cae1edc61887bd145a1aa4737866f146224d4397813b02f919be586889b0cde245c1f285730efa170425885c50d6919be7268bff0fd6125c3b58485150e399c283464d946619341b5c05f147a290418f856903b608ac3a78a310522031c49a872f00f227a44568581047208cc31480e9059225941e783030186113c0aa82b50f3e0dac3d58d7d074119b606389350c9b25943a7872f0bca1e8c3d4822d0d86062214cc6df0c0e2f8c6e2805f147a24d462a8ce50c9a37f471e8dd91b0e290411086851ae632e435e849109820ae43a884890cae1edc6188ccb139a138c5168e6f12822d1433689350922315415c87510912332c4e68941168a361c3428d7319721af426086570f6e30c42718a2d1cde118c28184970ed612145438e6709de0a62336ce4d17fe1fac24b876b090a2a1c7338aa08c9b031c4f485e50c8e17e2090ca41022228cc09080c7024621640cf843d0f9e211231cc4850ed5)) (q (ReplayFast.packedGroup 6 0x28c418f8a7b0be61aac36689e111de139c60c86b70e9e24944568375046a09543938c11045208ac6c6831506f60b64532826d033e2b0c68a41dd947e05fc0708667001a29044b2872f011222cc20f836111d2109422783a10e9e24943cf88ad121105f62f986ab08de0e5436e40db9306159c4d6841f0f22211204dc9350d0a361c6738d73179a1a9c28687f70ea212ec61087b71466315451a80db06ba28fc5208493147a23d45f18a31176e31a449384550d0e332c5f78d11147202340df823f0b8e393411d855313de37646518b590dbe35ec03f85db12821d3c6ec8a41011238f426485c70d722f34737857b013610bc6a985e31bfa07745a28b6b17fe373c6ef817d1b8a1f0c0768d34847728cc35c823a8af71cbc1d08563956a2dea1aec0db147228d41ae850d81b60df666d876c86bb28cc24986b9147a2bec11dca3b086a22443e189b91a6a29a411d8159820a066a0a3ca3107f622ac1dd809b0595036e3a78a35126a28e406d85eb147e277c29583a1028e28cc4b2853b06fa0d84492850d033608d40ac4147947e14ec39786ef163e1d3c55a823881b728d42f589e10a561d3c51a89351482051c1ae84ef146628e41b08cb902b61a146c38ce71ae62f3435386bd098230843db816f0ea212246658bef1a22118c2e38c6918aa249c65a8af700fe35ec2ed850d046a39bc6ec83e50d721db41d085291526055c4488887054637146fe8b0d1b9a11046ef8b4501b514ae22186471655055e1b18a3313c223cc222877d070a28144ab8b9d06ee0bc42e0819b0e46055c22e88a911363492294c3a1046a154c1bd825507ca010428b888705463634492803593f600d228bc8f30efa0e145028b9d0071143651a837489df1db451c836113c217ac40781190dde239402081c111de07d40e988df06ea08d46c6825504d90dd651d88910a850d762f58a39092610c440781190dde08d42a9825513de0dec1b0876d11de237c1acc041038236340e9826c828f290451a8a3d086208d412a8a39092604644db85eb028e28d451e84930dde24d40ae4147946202340e388e5151a01040e981f51aca0e843a7826d1b1a26dc2f5834915fe051a12ac35d06ea0d620aec3fb0bd627841ca88ab11de0d7c3bb83ba82b713bc52040919472095469f815d02b608ac472809114c913be624876c886328ec21a843089db27a429d86cd0c81139e08c84e6804f2f346568027189205ba273ca9316591336387880c894f2f340b7893b196a034e5fc8bf701a613e425344cb8a9e28f206dce3d1c9e036c36f449b88822d12249c825146511f64a48a3288b3092c71d4447903e33d2220cce909d910ee6ec84e2886328ec3e18446804f28c40168be1179a32b4013843088671ef419ace3d147a2a843d98334883322ac3ec85f0819738f40658a3c87ef1b342b383cb832e2ccc29a863e87871f544f0890a873b195425d43839c9e38f451e8dcf1bbe13b45a28bff1cce30d44f68e41152e36246a5406d80da065a1bbc55103150db62ed824189c616ac0b9899f128108fe120823e80db1cb4036436b88ca2c64527435f8c062d9a108c50317fe08421a5cc69179a28cc62b8927053105f671e8a3d09c620745168d4b0fd639040be89f31ca618c461a8deb1bda398c4298aa0866b33dc2e44299943e288c14c430b8ace28fc12188b2860722a44b142e588fa281c45c42cb9462066c26e844108e62cf421d42c992ca14ec20c41a7968a38f43df8a97150a069a063c8711bfa38f403f8dcd0d5e1efc6208a2d168a38f451e84630a06393c5ff8e671bb2031a15fc71512a234a214ccbcd0e1a2afc04d85e2831f11640c742799c86144a136c57b0a2d094e6f58ded04da09c455e424b88c62cd2121ca3f0e5608e651f83a3035f28fc57241a79c7a28f4720851313e62a1c24285630ed506866e281731b9a30b20c6c53b12ca0fec36d8418831327844b2872f0a760e8c49041818a7a14120bfca3f0a7625942ff83c281971efc54b8a2d019505f63f5838282b30a8c0ac88f282e737642718ddf09da16aa0b7c6a7106905b617e869a82bf27840af416393c22e3a0afc7c3134d053e7278a3f147a38f423185a4829322ac492413b846635a209bcccb139a2502090c9e102fd03de6ef8c4115022a142d240cd86ca033206dcbff1cce2a1c3df8a97145a390428a8e530995030e2138bac80bb24d40078a4101ae030c530805c81af28e40bd8a4880bb030c225805d1482003c51c8127010608a411584c50782278406b861118ba036c3ea405d801e28e45208127147e19d43428d730e9e2e6c7278e6f1b0e37640618ce71bfa020c0ba8229045614246518a3318aa13141e5848918920f0453c849b0262332c32b8be103262fbc15c8d11195a2bdc03f808b09c6048412189e101ee28f471e8463145a17ac3e187e700ba04966e2894104f104860078a391482049c0418a3f045208ac26280c30262112c3a788ab0bd627844fa8103020f3504398834b162503de2258a33140a22ac29289b70bd6167c11788ef1a8a25a439182530e220a6c41782bf02d9036e22588ab01b5038e29589be80bb112c6f58ded1026213454a891480b7017402d40db9a622a5206bc8ab090e0fdc24940cd96d6207a063c9cf1869030e00780bb946228e403b81f1148224cc0c2839d0e69022e34287c080cf) (ReplayFast.packedGroup 6 0x28d2009cb450c8a333c0094027804e221c0ae8a330d7224d407584cd1472009c2388a3103d6221c0ae8a3307ca24d43a5844507621f541e4842f097e13dc27a810501b20fa40aa40eb81d60f220aec027126a22743a584cd02ba28e40d08bf5101e28c445283fb0f4e1372266c0270bd611564f0893508a314ac1e4c89d0e9627e2036c3a300d90dc65e6816f04f9034e5e680d2804f339c04b8d73179a1a9c6fe8a411cde009c5198c5509261fdc2e38751097630841e48ccb0ede24d46c3868517de34443b68c4918d2249c65a8371004e28cc0c143719b8a273436f8dd90999060e4f080ec8123095c0cd40279472290473781831bfa057467380971ae62f343538549012204646c3816f0e9e1a144078751097630843db876d011a2fd442a88e5151a122465181f71996009c5f78af71a2235ec03f85db13c223bc1d089bf07f21b7c0cd87bf060e37146e68441168a19141b888dd11b623546af8b7686e3053c228844907450c1e448825681a7030c0698b588307060c6fe815d19ce025c6b98bcd0d4e24d46c38685148239bc1b88a3318aa1fdc2e38751097630843db83070792332c5f78d1108aa0dc4519830714720e543b6843f14ea1e5c20c869a88ab28c45f18bb718d2249c65a8dd908aa277436f80ed1b8a2734266c941034e377c23ecdcd00fe328c5ac445598aa2f3451986851b0e35cc35387f70ea212ec61087b717de34442e38e3d147e393c23183db161e2fe45fb86df0bd613e43de833502c63712076c6b9086a22443e18d3504ae03b40cd43db9ae6361c5f78d7b00fe0db21e4cbcd0d4e0aca1b8c30717ea1db2183ca41126a39bc3428d87030637f467380971ae62f343538cb90d7a17ac3b684c102c631246108dc502de328c3db8c310ea2009c4e98af719961b7c03f88711b9a1104165c1a719d1026e6e28d7b060e026a0c1c15d1472025c2498371030628c449a880f07f622ac0c3872305950dc62498a39136e17ac4f0852b134a24d4407876d06c20e84472874f124a26fc41183f91ade107a086c10d0e69057604b815d147a124c44389b714722c942f589e10752290446281190a8a1db40e3828f8bd626dc3608d6506e225a41ed88d310ae10a45bb41a1947211cc2388b7e82bb28f40ae817183061db20aec0970bd627842958a3d0926339c6b986bd179a1a9c65c84c1184237f44db8e3b14721ecc0ae88bd148239bc7278119126a361c3b683610f6e3124546816f19461d4401389d30ac22bdc5f7807f00ce1f046ec82410b7d057651c893506c2025c2f581631b8a339c6b98cb9179a1a9c35e84c118421a146c387b7186228f44db89e1134a1f743fa8e6f148237f471d8a3902e228f424986ef02b905c65188c491b1a05bc2498acf0a561d4408c88e5158612240e08ca303ea332c0e9802702e2273457b807f1b9a05cc72789650a761e2a0c1cbf5087e28cc2ae847c8137363c0d04097946a025c0c18511061628d404d809714820a3c0c185110d560dd43938235126a00444ca8a0707920d2e1bd8567113e30f434d876d108a0d845198c4b1b1a0c7c08c81dd00ea2b0c6b54183851e025c51a800d147e0dd411a83631402026c1478097001a28fc51a8a4115d611d449a80111bb2118c2378be30d2a339423c86851b0e281c6fe8e6f132a0f2471e8d73179a1a9c65c86bd098230843db869b1466058465185690ea20d2c4e98cad0dbe01561b28ccb15ee2dac5f78d7b00fe373c688818308821ef402a8382879328d404b80da851f28d404b8157947a036a0a3c7d10291025e147814714660f9451a86b91482055c04d898b132a265c51c893500220d74096812f07320dd457d8a3f01c223d43978a310e3202341e488ad05461d3c42c857b00ae025c593435d946628e454c8a310dc228ec57d88f5147d0c9e2498a3c828f055c5fa89350e9e051a0abc74f0136262c4ca8999146a0c9c519893502ae2c9444e852b02da0e8460a4157926a1a146738d73146a1af45e686a719721304610832718aa117c3a8848919961dbc6c38bef1a2228cc147876d1482026c4c58995133228e40088c49011a124c634852b0b8e0edc4938cb515ee0d74549812d025e0e642bd8157054627e20abca3f074228cc1f286b902ae031e7378a3b1b86031a1aec52b092628e40468a3306ba224444b8a3b046a2d4c2948b0d147d0d761d084931472023451983e50efa00ec4df89250f2606bc2948374864f0a3c3b68a41013626544cc8981147228d408c81c70d8235942a4880f124a2bcc27781ae851f1d3c51e8a35092628d451e84310eda290404d8999130228e408c81c70d82074c0e68d65126a2b3c147897305b308d4046825511ca36340fa826c851f0cac01d832d0652237c144c235011a09546c68a4c84af10d41c884cc83bb0a3c0e9832681872d642e386bd18ae030a04dc935146a026c35581dd14660f942b38493148228f400882d9146a026c5a081dd1466026c2ac8a350be61aac49a8a41092628f434c801107ca21141ba872713de0dfc12b852b0f4e1c8c3a78235147a0a240ab42d9947e199c00684c906c222ec4228a3b085208d439384b913de0a8c397841f0e9e25f4586423f824e245a11dc38f0bee29ca0eec09b126a159c51a85f30d56077451a809b126a036c51e823b06fe1c9c1ba423b81b628f4520801102fa))))) (q (q (q (ReplayFast.packedGroup 6 0x28e401385ed13c214ac0898e4f1482046473780f71bfa034c71d824b002607a467440d3926a37145e686a702de1d442908ccb139a1a146c38d73197228d435e84c118421edc61880d281ef237c01d874b12e5025e49a8a390eda023401385ed146a278429581131c9e2b3c52081191b8a1a146c38ce71ae632e45e686a70d7a130461087b7186207c44f885690386328c04b80270bda28d45e6806318ae0f94306851b037a2d5204bc0970caa1a1c2b08af7139a01fc07b411393c21cbc4b288bd0a76287207bce3b1bfa39bc6e28dcd01a705cc4a24097936e221c3a5828f0751018e22f827c804f009c52040538f7a03da013c02714f6009c04b8a35044a014c03180cb94761f3c21a89b91122159c2f986ab0e5e2d7c3e188c907461554534871701a612043ac8769102e1172031c05312ca009c2b38a3500c6038420f806d08ea2ca2031c05313ba122c51e8117063e009c2b38a350be614ec0ae802700a6089404b848b147a28d435582e7022e17cc0658a3d063e04640468ac303ba0c5469f822b00c5032e672856918d22f3406585670be61aac264813d083e11a408984ec8197315c4938ca30d7a1a146c38d730d4e05bc3a884bb11ea2f8c1b886870cae1edc18f850f08c639bc6fe86df0d1a109c4668bef1a22030c6bd807f0bb613b41838dc51b9a11045a280cb19d105762ff83a303120bc41e78075018a257420f89a9167d04f6046813c822f009c51a805301db159c51984c9083e17cc27681130a220e8c0768844822711d438b83a301db1ddc37e40d38f9e0e3c4224053946a0dd41128a3f004e122c51e80530ad2044c6728a35063e06045f1837108c6393c7378e3d1bfa328c3428d87179a1a9c0b78751097635cc61087b70d0e332c5f78d1118d2025c1b680d31bb2025c4f086df0f7a16ac4a089cd1b8a03b2069cd7b18ae249c0694113979a1a9c51f8097004e122c51e80530ad205bc3a884bb063e27847278e6f05ce08943428d87146a17cc3558dfd1ae604640468ac303ba34fc18a822b04a6018c290852b0cae1edc1b8856103362fbc1838d1100cb37146ec843280c70cb40468a3d063e044c08b80630466322403a8d8d045e1cec55e8d1f0c960de41268064826b1a146c38d73179a1a9c3fb87510976148432b87b719962fbc6888c550f7a0f6c2d58af712820ed44e681350bc5014e0c18a33091628d402980270d2a22ec6e282250d0a361c6b98bcd0d4e1fdc3a884bb0b8e315404b85f3147e278428881cb18d2249c65a86870cae1edc61886bd1cde37f46ec815d01d72734075418399ca08ec66582250d0a361c5e686a70fee1d4425d8d7318421edc5f78d11091628d404b8a330dbe28f451f84631c9e39bc71e8dfd1bb21ef42d58941139a37140c1423b979a1a9c3fb82b2839728cc2ac83e50d9a1aac27b41818be60e5445583fb12361cdc5b487290e92229a09ac3071b89014e0298027012e122c51a8135147a0c7c2b385f313ba2b6c51d81810d9a139c18a82d5079e01d40628907083e231c3c883a28303277456d8a3b0e5e28f418f89650ace17cc0708907083e231c1d187170836067c21281190e6a03a43118181079d05f65418920826b014c0138097146a03562b3830309f1014e2458e4f179a1a9c27a816f0ea212ec11286851b0e025c0138a350be637f46b983350a1a2f3435384f502de1d4425d8c69044a1a146c38097004e122c51a85f31ae608ec62b8927094e13d46348bcd0476315c49382e7147e07ec2458a3d0a1a0c7c2318e4f0d4e05bc3a884bb004e08942b386851b0e025c51a86ab1c7a37f46b98119011a2b0c0f5880f0226072c3a78ca303a632b44e986570f6e05f45f184dd1a4e00940318b65026a1af46298dc518fa03ac2b28e6f0e6a30c44e6841f02e6014c6c88dcd179601fc06a862689bb28ec44889b9086a2b6c3e18ad3162a205449244a799ca353c6108be30f6e129c3438ccb17de34441e88ca301a50cd629089e1070e195c2958dc50f6e30c436f8e6f06e215845f789cd0876376419a43d1947a28fc2318e4f1c7a37f473784dc82fb22ac1fd83d102f908ee245850d147e009c2b382e7146a17cc35585590d322cbc09ec3e503f628f418f86ab02322b0c0f581130396074c09e8063147622444dc84350475018e6b580631b191436013848b146a28cc04b82250d0a361c6b98bcd0d4e13d40b787510976171c6348c55124e32d434386570f6e37f473783871b8a30c46ec815d01b327342a580d882bb28f451f84631c9e38f421d815c89eb009c2b38097091628d451e84f5021b0c0c27c810d022228f41b7410d81c205fc483810d074513d62458a3d147e15a40138a330ab20f9451a8a3f044a17cc35584f508ea278436684f7165d13e62f986ab14660f942ac84c9120e107c46383a316161c5c21489b3135e188425c888d06d513de3a7823f10c615cc42285850b1e164438f864089eb28cc2ac83e50a8222e448b858a821b067c08644ef89c6026c2d586af128113766b98d7b1b0e13365f7836c897f0c7c3558a3108de1b4c25f844d97d2203c5b4844c897f28c41fd86d308de22ac0c387230ad50b9e0138a31146a1f44112874f14620b9a245c02708e3036c51a43e989162d721b6cdd914520db20d0cdd909c605762d5810592821b7a075c8cd01b3328c6704027804e) (q (ReplayFast.packedGroup 6 0xc7c25f8c6902de1d4465184bb195a274c32b87b70186018c23840c39a4e1a340668ce50302332c5f18bef0ffa030c07bcd1107a101a651a83751482018c49a8069146a009c07b8a330ab217b42498a3d0d561b342b3822b045213145968c3d08ea00440a3c9950d3503de3a78063126a01a43668567146a1aac01385ed01ee1cbc4f485ff0bf208b422e86431152226c276822b0452131433389fd0a62062207bc063126a01a43668a350d56009c2f68135063e278429580f717d225ac407895f15762da461e847500220cbc1fb894711360eea07bc9350d0a35cc51a86bd179a1a9c65c84c1004e17b40318069147e04d44f0852b03e605bc3a885210cae0bb43b78d8717de3444231876d028e237c5f18dfd045608a416d8ca3098a35ec03f8ce50bb6036c71e8d270d1a29141b28b6b1b9e024473780f6826b018c076ca3502ad01a651a80630d56009c2f681cb1482018c2b3817f146a036c51e89e1004e17b409a89650a7617fc1d180ed14360c7c17883cf00ea01a44ae841f037904d601385ed146a278429586bd179a1a9c65c84c1126a1a146c38d7302ce339461087b7026a30c46e28090826b018c0d7846f17c6059c7378ce51c9e24d451a80db147a159c0bf84631c7a29ec6fe813500c6059c7378ce51c9e24d42b3817f146a036c51e84631c7a29ec6fe86bd1972361c6b98bcd0d4e15a41b8816f19862bdc3a881e98a4223346bd84cc826b1b7c6ec8134839728ec448843502c6294c05389b914e6042c16b41bd93522c8c53f41af926a1a146c38a350d7a2f343538cb9098235cc0b38ce518421edc7378e4f00c6159c0bf80db147a118c71e86cd0eda29ec6fe8adf1466315c18f8d2708be060434687510a422f8c1da81a799962bdc5f78d7b1a220db20b3c063126a28d435e8bcd0d4e32e426086851b0e35cc0d381af004a1a543fb838702cd06be51a86bd179a1a9c65c84c1126a1a146c38d73035e24d451a8063004e17b44f0852b01b628f42b3817f0d7a2f343538cb909821a146c38d730ad205bc3a885210cae02443db8dc5186106be51987f71176059a0d3ce4f126a018c51a80db147a159c0bf84631c7a29ec6fe89e1004e17b45e686a7035e009423a8e6f0d2a28cc62a87f703960e1c2e381a6834327340d041af926a018c51a80db147a159c0bf84631c7a29ec6fe89e1004e17b45e686a70a2239bc0d78e6f00c624d42b3817f146a036c51e80270bda278429584631c7a1db453d8dfd0d7a32e46c38d73179a1a9c2b48d27101e1d3c634816f0d1a05243a8852117c6328c04883710ffa0a642b08cc319d6026a0d7ca3318aa1fdc0e585c71176069e3a8852118d2371449386df030732d42b089cd087616ac0bccdd91281059e3a8813d8a4237141d940f79c9e371421d8441088e28b45a28210812322440484063804e28e4031809794822c0a031ca41004e28e44ba8a35012e26e421a8891004e17b40318a330d7204f2031c097004e17b4031853b146a29043b689e1137210d44488a39023202340b382571229018e49a86851b0e339c6b98a350d7a2f343538cb9098230843db8e6f147e393c0318e4f147e24d43428d8719ce35cc51a86bd179a1a9c65c84c118421edc01380971cde290407b8dfd194619542448ccb17de34440bc87c3169105e651e8e3d08c607cc0b78177995a0572031cc5509261fdc51e8e3d0ea214842318ccb17de34440318a35004e17b422a40639bfa018c0aecaf71af601fc2ed8dd909dd03de5208a39023217b44f0852b01ee28f40a9c80f11bd03de2f689e10a5603da09ec2571751025e51c8027148225d451a8097147e277472680270bda14ac283813c812f24d45e68097146a28e40138a411cde054c249897518aa018c4b289dd1b8a339c2f68af70a5601fc6e68dc519ce1a9c62a845f0ea2018c3438ccb139a11043428d871ae612ec61087b718621b7c46f8dfd0595054e5208097146a28e40138e4f092628f42318975027b24d46e28ce7179a1a9c04b8c5508be1d4403186871996273451a84931c7a39bc3428d871ae612ec61087b71862009c2f68af713c201fc2958dcd02e637f41e440979472009c04b80cd82ee05e439a40979472371451d8ce7126a1a146c38a35004e17b46b98bcd0d4e32e435e89e1098230843db8c31012e28f471e8e6f0a5604f40b787510a42332c4e681530e5e2a846518cad15ee01fc6e6815d126a37146738bcd0d4e009c2f68a35147228ec3b68097027a05bc3a885211996273451e8a4102320c7c4078153194632b457b807f1b9a110418a88f517c62784295808d138a39bc0ee86bd1972143c12989350d0a361c6738d73179a1a9c2608c210f6e30c446f868d1bfa291406681a682bb39340b98dfd164a1d4c11c4153926a37146738bcd0d4e009c2f68a35147228ec3b68097027a05bc3a885211996273451e8a4102320c7c04689c51cde077471e86851b0e35cc65c86bd0982014e61087b7186228fc7278463062a094c6518cad15ee01fc6e68dd900a504f651e880f13c214ac520831f0ad228fc070872f0a7606bc28288c70e9e0f3c074857a81a706ac2178152812f371449a8ce7179a28d404b816f01a6045e6e6807f0609034e49a8dc519ce2f34353809702de1d442908ccb139a11043428d871ae632e451a86bd098230843db8c310876) (ReplayFast.packedGroup 6 0x171c551824319ce30846c387b71c7a1d9c5f083b519fe0f0e6fe808719960cd40da43b58faa2784518830d078622840ac43b38a560fe41dd43af948208f421f43a794761c543e189b91712066c41e86fa873b107c49443978faa2582052ca3d014908f609681e580fa216203bc077047a29bc21041b597de27646ec8af1037a06d40f241418e460502183c307147d0e3e22589e112a90a66264808903431d4c0cb413394761f2c4dc8883026505be13c816f0fd6068409a876b05322672183ce4f060d0de667f8238866b328c11c4307947a38f423180e284a71bc453382530d3d00be1b1802f16710a165308a310c8e110c295828516350bb61a882b595460a7e65188fe83cb2d14071ca2d053d01760718a3b0f86038c4618a41044238f4651805d01c628ec6e1800f19ce35cc49a8d870d0a07946fe8dd9054e1abc15a8a4100ba27842f58a3d01c628ec3e181630d5e24d41538dd91c7a370c0078ce708c615a462a822904560d443ab8655073a1224665803d139a0be447683a10a86066c1c88941145a2bcc57682ed0e0d0ad651f8c3314622f8c512849118aa19541ce82b91842274c3db8ccb05f227345168e4d147e141c2a682b483cb290402e85eb01c628ec4dc874b02be058c43b85e9060e28fc11f81e4860f1d4c1d142ed92062d14727829e83cb038c51d89b90f962e2443f85ca81c72904112800f045208ac3ab81e50e9e215451889e101c5017e3428dc5194e017a0f2ca41024e003c4c389751482003c1838a2518aa0d440938ca3073a19544e886c11bb2089402e8855146637f46738cb90912278435e8ccb007a14ac33b82ed18aa0d4432a84891996361c35e8cb914c22f8c15c88ff175a341c4b2839d007a1a1408985071c7a19dc6b989d915e206d40de8a2d168a095c14f8e4d0e9e0794481833483cb1af465c8c5517c60ae447f8bad1b0e35cc4ec868513c216c40f242ed947e393c1c78a4118aa0d4465186550912332c6c38d7317de1a144f0852b073a00f435e8cb91466118c11f874f01c62f8c15c88ff175a27641bc8af1037a172c06a8b450ff61914176438f947a14944db851b14260c0c1ee819b128a17ec20f8723074e0de66b98d8718aa2f8c15c837191fe2eb46e282e7092638f2071ca2707f61b6c2d480e2866b1a1464b81e58dbe0792183c935060d009e4f0802685cf2fbc37689d90d0a0b9a15ac94105690c1e1838a41001e0c6e03b807d037e2162183c9e10bd61142181ca3d0a4a25441cb42ed853e183471e42e7836a28b4650849b053d08460c78210853f2ffc281829e85b7361c683822e85af2d1465082d6856b1f9c15a42cb9bbe25045168a971502095e18d8256856b054c5a282b50ed5095e12b82cb1c9a118c26542d79bbe2a5c32282568597145414f4257999e1fac0a9876b090a063c0d0825713ad0ad61478484856728e42f98d4e853f054c0c786388533398c12b8586851f2ffc0c7425788b238f2126c62d0951090e3b384a8847706bc3b342398f6225e20f2c1e5152d06f64a084410d5e06f2117c6850185084609a89d70ed6398c4ce41e59bbe06f66e28ca0836b3764069406b80d601bc12141af86d2124449841a19cd2348a0c7ce671a4505be7218e5282cf390441541539cde125a09ace6f1539035668884e281a71eec27140cb9862138a061cd110f79021e65a868680db15240a9406994ba0dda032c5e509d9018e53381b4807b184c0c940218cee0082013c5eb1aad00865208069004e030c0318a35126a008445880ca8043290403480271162018c2b380c30e5e28d435580270bda008451980d507ca156426489fd1406107c01e874915f21ddc38b8429084a04d43ac888d0ebe15cc0cd85c108ca14c4471403d8042018c0618a350ace28cc264841f01aa280c4fe8069004e17b44ba803d126a030c397896514660f940318567146a1aac01385ed00de11d42148d3d084a04d434183a1124a21d40cd888d0d8a118440b85310eea1c1a01ec5671466132420f855907ca0fa451e89dd0d560e8c0cb89a51646183c4d48705135e0ddc0cd85c10b8a063c23240218e9e2f34353816702de1d4425d80c3126a018c51a856707d2259403486851b0e009c2f68d7300423934070841f1cde25d46728c210f6e328c4e98ccb17de344403684750dbe29ec6fe842501220192010c56707d228f418f89dd11ea28c44b2872f0bda07ec01083fd045608a40d082d505e20c5401e880b0466021c0cf803100660e8c4908537083e065c4d289a9075609d462c8d808043159c1f48a3d063e143c47a8a3103f6259453d86ab0bda147c4df829f10ea22a421780d3075e01d41e782d5062a08ac114803d1016021c1198033050e00840f28d80834328f418f89dd079e01d407480c510b2107c0cf83a3037a065a0b3c74f126a030c0318a350ace0fa451e8965004e17b42b482b5137e1e9c2764135946a018c35588fa8187009c52080c3116201a2061ca3506ea1d3c5e686a701861fdc3a884bb146a124c51e8e3d146624d473786851b0e35cc09a8ce518421edc65189d319962fbc68881a11b8a059a0d0c3e5146a018c35580270bda224421a89b91a6a1c946094167947e118c031893514f637f472781a0826b01a4520802712e9030e031893514f6290451f8069146a1a146c380271ae62f3435381350ad2))) (q (q (ReplayFast.packedGroup 6 0x8d4036880f15f61d3c4f08b530a562492012c37500da003451f867700b617944f0805f0a560e84520802511d60a4408c8083063e203c3a78315029226fc492822b07fa0fe4456858103361f7411981ad034a03a403b8983004e065c46a84490d2e12b448f40778a1e0f3c1c682d3055206cc311406d80b6055a02fca41001a016c01288eb03a201f42a3885880b7016c006805d948204640ba405b8e9e016c6e18dd9001a19dc3428d8719ce35cc02e8c690d7a29040418501197202bc61087b714761abc17c856d0bda1f0c4dc89e10a56017c51e880f00da05246fe8be3060e08ec5a28489026d017e51d87150155016e3a7800d1482020c4bd805d147e19dc280856d0bda1db40fa8119138a27842958dd90d0a361c6738d7318d21af465c80af18421edc727805b03ba203c231825311be05246fe8be306d208ec651848911fe332c5d689d9006e06d46e28e3d02c6233c64b405b80ba020c520800d0cee14042b685ed13c214ac3428d8719ce35cc63486bd197202bc61087b71c9e28f471d89f9113a22ac6fe8be306d208ec651848911fe332c5d68945036900de34282f9139a250416b400d80ba28cc01b89650a76017c52089e90e5e016c2f286cd0c821e9c03b8a3b0112003426485e914d501de14882350e9e2d4c3d1405b948228cc02e8037031a28c46348c5506a2171c55183cd0ece2f8c67f808719ce332c35e83350f4a376402f8d87010617ac02d8dfd00ee28ec6e186af10e20b6c4a08b450c8a19dc6b986850dc627646508ddf152e0244069c421194632e450f836516d62074318816f04f239342318515031e04d43b5899d1cc6059c15f8e3c812328ec15387c313d204bc09683991476150c1518a7680ef00dc39789e9146601740c68a3112ca017c5208083052208d45a9874f045208ac3d18077098a109c5a1822c80b702c414c403786ea017c51f823513c21d3c1488b53146600dc2f280a515f614ac4fc4037947e00dc1ba805f13c217ac5208a3301060a4411a8b5300b61d3c114822b098a0f0453c81f7020626144cd87d90fb60edc181819715f60eca02dc5eb13c2017c04183b5084214ac3ea823505222d4c3a58141033500de01b8a3b0f86016c5f1811280b7017401b8a3b1482016c1108c6918aa28cc2e383d106a22a8c1218ce71996184c0c98dc31bb21abc17c89cd128237f45a286450d0a35cc7278a3f1b0e0cd4032c9d91942377c54b8ccf0fd6124c51e8e3d08c6084202dc03714760a9c1e4403780be2904096812f073227842f58a3f1466020c1488b53006e27842f583b500ca114201bc85911ce1d3c114819f0096061437980910f86266c3ec869b07f200dc032852b077500de148805f005f2904096812f0732124c51e802f1596099c1bd804f006e016a048c05f148204b4097874f07320a445a989e10bd6040c0a086db14620194295819a80cb017c0bd83ae80bf0174519809100be1564366853b0556171416483f912ca119c4ef843d00ca107c069843d083e1b342f580e301e6280c33540f385f611d445740e38bd62c2c3c7869516520e8a069c89b073502460698dfd1c9e28fc02e8c6918aa0d4451985c71546090c3b38d870d7a376433b8d730d0a2adc32b87b701c6017c06986771ae6361c02e8c6918aa0d4451985c715461d9c12b8ab70d7a050c5f18159119a2fbc34282430cae1edc6ec8dfd01e61b7c0618307168a25044e68dc5054e0242071ca3b1b860e9c3578a3d1c7a0be423180e3168a04cc4a08be3139a23340accc6918aa33fc1a88a330b8e2a8c65187b0828727842f58a33148210642fe8143083e06940f2835e828722ac22586cd028605540ac8ad502d20a1629a864084af278436685eb146223ac20c83fb115605a429a86410e9e22fa099c7c302270a9c455838e81a728cc02f86cd0bd60b9202fc05d18d231541a88a330b8e2a8c1218ce707a2332c3098193026606345f18cff066a0e5c02f83971bfa361c673805d18d2315451985c707a2332c099818d17c60cd468389df06a22a8c1218613032617ac6ec86771ae61a144ec8af101a6109c165405f9bfa361c683805d031a28c46ec86771ae61a144ec8af101a60b2c6c38d070cee1a146b989d915e23764069872f1bfa277c2f58a41037a2d14322831b19720a1408985071c7a06d412b8e4d00be058c48183a103360e44649405f99ce1af4651805e859728ec6e18a630d5e328471e82ca884f01745198a41025a04bc0c68a3112ca0a4411e82330b021d3c295887a872f28cc09984c912ca277c058872f0eaa0e5a19acc6918aa33fc673835105db28cc2e38aa3066904ce02e8c6918aa28cc2e383d106a22a8c1218ce71996184c0c98dd905da28ec6e186af0266106e6fe82f90cee27344a08b45057e0c1a1e8c35115461d9c55b413382660bb651f832708c629047278ce700ba31a462a83511466171c55182430ece361c35e8083092638f41e886771ae61a1461087b7045208ac65189d319960bb452083d1045208ac4f085eb01060ed43f8845085db37f40da8bad04720bb467f83e999721fc45f043d1892638f44f08a3f064e118c5208e4f19ce17ac02e8c6918aa0d4451985c71546090c3b38d870d7a04b411088591ae61a1461087b707a201f465c84890a56332c1e4829f9bfa06d45d6829e87a331a462a83511466) (ReplayFast.packedGroup 6 0x28e406d8a41003628f418f802103b638f40068a39002227f4501800f0ace1aac02d82911bfa17cc672868518d2361c25f80791bb2005402f82430ece01a408e8115044208cc6b9874f10b20a1c5c28c21033e0a843db819701c2009428780230f561ebc2cc8ca3040a274c6e28ccb139a00745168091168a2504533852f00c603c41a140698e9e003451c8567002a290400d8a3d063e01a401281970112067c38b872f13ba1adc35585f3062a216407483cf05aa141443a85930b421962034c00f003628f4634801500be1d9c121802100b6003451c8a411bb20c7c0ed8e3d002227f450186ab1bfa17cc67286851b0e28fc33b83150e9e35cc196832918421edc03587ab0b32018c651820513a63714665806880d729040068a39002a159c0118859034a065c20f879080d30be44e680688047003400a80211472159c14885f3033e08dc0cb858108ba1c8c4f086cd050900563ec841d001a33940798ca3001e28e42f9805b1482006c51e831f0e921ca4081806b002a003451c83fb026622ac4538b68802b2f8c1b489d31996159c0378dd91c7a37f43428d871b8a00541038d7318421edc4e6801d145a02445a28104802b004403b89890036016c007800d1472159c0108a41147a12fc65180f3020601ac03787290fb206a46ec831f1bfa33943428c691b0e00540118a4100420a4400d811d022a202c119804b0b0209a441b853e80471adc33b83151ae60cb461087b70046332c4e981af17c60fec0c340778036003451c8021147a1ca43ec8a21002a2c8c4f040239b8a290451e831f0a1e01e40ed8e3d052219dc4e6801d145a02445a289411bd6050c297824f03b2008a00aca41147a0c7c00a406f948228f43ec806f063e003451c802113ba0e8c3e789a9164600565d2822b02762162008c6851b0e0034672800f18d2004409a8be306d2090c02d8a411472159c2f9811308ea085451e80bd165a08846b98c210f6e006c18f889f0aca107c0558e3d1bb208ec6fe8ca313a6332c5f78077145a02445a280c313b2005420e40c395e206f205ec00d015f28e436640ab801a28e42f9821505f6009420f4077818603543578b0480d325045168b450121009651e872f13ba25940068a3901c22324062853702f9006e0068a391466156435481210022016c00d800d147228cc0078c550b8e156403b401b8dbe124c71e8a3d004a003451c847f00420a44519800f148202ac14387dd1bb237f46348c5506a2171c55182430ea2006c0438ce5199600f43428d871a0e08bc51680af001a28e423c84750042127c454889b146617cc354855913ba132417d83a30e2e27f44d28b23135226bc2328068815f02445a28941015d0096249800d147228cc00780251bb237f46348c550b8e006c2ac8e3d0dbe02f45168091168a250403b8a33001e29040068ce518d231541a885c715461d4451c801b010e332c3428d871a0e02be57889d9015d02ae249800d1472003c45680251bb237f46348c55003638f436f80bd145a02445a2894101961f0c05540cb9466003c0068ce518d231541a885c715461d4451c801b010e332c2ac8dc510e201de6518076817b3764519800f148200346348c5506a2171c55182430ea2021c6728ccb007a1a146c380c317de02be1108d72804b28cc4b284c9004a1ddc05e8d850939024671e8a3d147e393c23180e2803b37146ec80ca802b024400a8141003a31a4010801b18ae128459740919af2044c51a401d801e28d200dc53919fd00566ec80af1c7a006c6b98a35001a17cc6728239002a1f6c3ec8d14802b02444f085c7146631fc63e85d10bae0054520831d1476081c0108297147e36445a58d9714fe26cc4d7866b003a013417884171136326c130813f0e462134383401b9b0e2fbc00d40af946a17cc4db89831346231409b401b828228fc2318e4f1b8a339411c8015003614bc17c8a2d0fce14bc51f84631c9e37143428cf712822d1405740e38fce02be14780ae81131f6c23a808880bf0034007805e802329040088020815f038c05781528287094c52040918da202420a0c00d146904de0068d62826b00341594133801a246a090c00d1879044e0068bb081c7038c3b5400d801a0082081cca3146a003c634824c81e7328c51a800f18d218b2071c485015f290449a8021002228d2044c609084901de4258c6919ca28e4044823917c61b4c03b405b8042016c51a40ab93c2248a048ca0312d6279c374400f801e0082044c2b918d2171c1bc407799fe31ac5f1400f801a003c51c4011801a28e403b8a310be6004405a407780ee278415383750f86016c1ad88ad11d901de02d8011001a28e40078a3b06b622b403b808114760d8c02d835b115a1d3c11a89e1001a28e436685e5072623bc4fc4081947e038429d89650e5e29ac4c7812080ef0034036ca3902ad017e51c85f306d22f8c29981608023260c0088a3c80b70034013ca3914f50096397879907f213244ee839c801b2904112802513be17ac0138a41001a046469f89650a76020c0e8814b0e9e08ac6b8864114a2114c31e8b1f045a3034321892503120e8c44d88a9104624b43358531166e26944fe8174804f0204012ca41001a0094036808304561d3c4078027002228ec3e189b917120e8449289bf07f2150c4368197183a0a8a013ca3f004a016c2f2800d0522)) (q (ReplayFast.packedGroup 6 0x6ac499812703ae28c44fa844b1066001401289350e5e0fc40608a3f0f3a027c1988a3d04ea088418a8033055e0ac405f82ef037d030610d8a311482049c519872f07e228fc26b833100d20c544ac811e800f001c10581d8813f074410f8a34809b01bc1f9403393c20ee4416853d0f2a1e1c338401b9b4a36f400d4031861e14ec111401b9ba236ec6f18dcd1bea377c7028df10c5e380471b84cf1c8a38d472b8e411cce394c3a08e630e861cfc22b86d91231002663e85d518fd000649a86771472033451a801b0f5a28e452083f3137e0ccc019845d0e52000408980308003006c3d683f3137e25ac4af8a410666278451c845d0e5201343d6845d0e621ca41f989bf12d6257c4b28a410666278451c81b1062a08a411584c5134e269404f8a3b11ce0024055829d03c603043d6831f06320c8c51e8a4d118a254c030800110b2067c0cb83d70efa1dfc25884b51381030651983e312b2170c0b380638956066a026c229045613144d381131472020c18a81c303ae074451983e312b2170c0b385730196156c2ab804c806329041998031062900ce52083f30f5a020c45688ab11ce0a1c5188a3b0536018c18a81b1025a046442c8a3300660f8c2e180c1019e066a031c0bf14660c7c51e871512a6018a089c12d02322164519819f07c6170c2ae80c383360aac24a821080c328fc338806105bd02ae3d68a31089620cc31d821b0186087406e409f93c202fc519831f147a1c5446289530efe018c1eb888f009b24dc055401b94722904093809f0666006c18a8a35006300144dc89b7147628f41488321063e28cc08984af075600c40268859001e08242be8965147d027e51c8a41024e1eb404181e5115a22ac579828714621e7c0f883fd013e070a0f2c7ad07e61e72071c3f10f39006e51c8a41024e27843d6801b01060ccc18a8229045613144d389a50016038c2d4866081c728c40f889bd038628cc0eb83e312b202fc3be877f1476032c25780911412282c0f280e311b2105205fc3e312b223e204fc09f017d037651883f10896037426b42279c1a0a6c7074223804616e210fc5251465087606280cb0ef9086e02d801d09ad02ae419863b0156030c3218a4e814728e404180a280bf15c402f857684332b442b941bf9476098c135804d05850096012806b09ad028e0f581bf0d42216405185ac842f28e4520856d14660f8c4a885250b86063c20a855d03ae0702081c9ef020620cc32180ac84231eb41f985350f3a065c2ca83d704b1018e3bd80630f05077e51c81cf03be1a82107c95f0b8a16d2037c79d00dd08361008cbe83df07bc64c411b823631ca103c11b18d9080e3b082018e8e1d140f7c34f03cf0d0408dc1c902350796506871c800f001c3b941d9800e0ce20e4c007064906760ce8c90838b0674647409d991e027463c40078ee2001c5df407b80f631da0dec07b18e9067603d809d18f506260ce8c5e80f706f432e8355069a01ec0c48c26837b067463141b3833a3182074cb4f01d106be5a680e8833b0d141a9807b068d03a616886c90d960aec07482b682d328cc2e1816882c306740b04135833e04d20d6c669148106ae51c81c115120712038c1ab00e1066e0028412831f15d4519411f8ade28ca078c1c9142d037e26c8a3080f70cec03d8c0104162fdc5fc8c0309d628c45f18be717a2063c36b407b81be03c45f18be1023e03c45f080df00f6063c5e98bbb05a21b2436582bb01d21b9208fcbcd17a208040c740f3946a10d44dc85270c3503c60cd8bea81bf066c5f640b394761c544498802815b20fc41d8a4e814328d44db80b2813b06b4331835704320624614821b023e03c4050809d01be02b2078c0f1178203cc332411f81e6082c08f8bd917e2028460541ad98ce3194107865f03130cfc0d6819b17e2062408f8bda835b301c32d819b83122f5c5ea827b031f001c5de4189800e03c45e1400785ba194432982bd000e083208fc0f1178e0c242fa80df174503c6170811f04ee03c20becbf717f213fa0b4c3df0af1059e3be83e282c311b41ec83d282b328c40a4814b88d611b40cb406f8b6a01ba0a4ca3109b213920a1c5e10bbe293a0a0c7ad0ef902fe51881f1017d04fe19e8216827704ec30183b88277107c4f08635105a18143018729032d04de23b84b8826b1f843028477084504ce30083b8824328cc1f185c30af1044e1f187ad0efd04162dd8ad90b69040e1bf83810c7501160cf825d04920112079c0a1181103c604e8b90800f001c5b940e9800e2dc2071ca2b0e3503864dc84350c49037627884f3149d02860508bf317c22f8c10080a101be096c5f981ef17462ecc5e280a104b6027410140a181c2028412d8bb501be2e9c06e81e68143096c06f809d043a001c05040e184b6037c04e828081bf027406e8b94813b08c404e800716e903761118227000f2db4002c00514b2001a005ca190015035650a800a8197284400540c5941e002a061c9f7001502f64b8800a815722d400540038dfe000a048c6f700050226375800a80ef142c001406f8822001a035c40f000d01a6206800680c7102c003405f8812001a02dc407000d009620280068047100c00340218802001a00ec3ff000d006e00383bd000900261d28008802b0e7c0044011843e0012000c0df0001003e06e8000801b28d449a8375001a) (ReplayFast.packedGroup 6 0x167a0a8c46f02a22c0c24789e9023228c40f8847908ea0694397831f15ce27a4345847f02a2046451a82250f5a2aba0d2c119146a1a4423c8475147a179c0cb874f04421eb42cb4151891e11fc30b8a350d161a54237847913ba26ac20f8b7d044a1cbc3a782490e5e06943a7827510b205441fe89650f3e1eb2124cb5312ca090e3d187ac81c71eb407141c387aa0fb412c408f8156070a037c06f011e28ca06ac0d518fa01ec06788a2842327841c44207840e28ca061c75b0eba084205fc0c3146902a605f80a8843f02fc10f4003800628ca10bc46f042d03c64ab80f08387070c65e423b8b860aaa118c7ad033508be24c877c845b01d46b542278d5e3712111ca390be61aea10fc0a90ec9006e51d87cb003502a605580dd18e2330465780a919a505863d681608187030c686421d87c6297210bc6d31171000e44883e5042e1c24001421788ea1ac44428717021615c2001c0030ef503c635980f08423170c2b9418f8b86063a103c83f040d08362f989b9161503c644780f0840f20ec1f1820681e327f44d880f0841717bc5a34209963a065a103c1430ae507ae0f58a40840302ac1004203946a032c35e83648403062466041ef947e00c20f6c5d30159078e3d681e283d70ccc54f81e78e9e077a0f2c9470b79078e1f9879e83bf1eb40ecc3f3137d075e00387f8836f1ed427e81b680c3397c0308e6081ab0354612407b80f6309204fca31013d06760ce80ab1871016e02d84b8836706cc40d41c18f5a07020e4c3e10ef9071651985c307be15ca0e1cc690385016e02d84bc838703042968a23011d027e272809f07de2b1426f4021804201a42da41c191f20f820dfc89114e506f601084b68237065c60a408f981e023c08d406f981e023c037404f811e013a065c08f181e032a061c08f181e030a060c08f018102fe0478c0f017d02ce04780b2800f023c00340a9981e023c05440a3981e028a026cc0f009a30ba0d9c81906c902ae04780ab000e2f7200dc01b147506c63008a0313b6269a0d7c7ad07c623e20a4c3f3029103fe6cd87b91b39018603080fe82070fcc2e185b481ff040c07f419989fa0f8425b407b83322de403d8c8a8357112c012419d94622f84525800681ab0354645419980f63232089c3f50225062606e8800826b10ac224813482c30f843c041498b8616da09dc069004216ea08dc0b3017e2cc204ec09d150d006e4dc801a8227156c0b0410385fe24ac51f40ff800a066206fc3fb01bd03d607a86f481d3257c3d589be81bb28bc0d940d5945e06f2067ca2f0311013e0278a2f023501ee517807a819728bc027820c818728bc02782028183013c5178206817f28bc02781ee816728bc02781e6815728bc02781c8800f28bc0278006815328bc02782011989028e0268778813f28c41f781488037220c00d409d9cce39a42a78e4f1ca501be0278a2f03ce290a030c92b060228fa026ca2f038a01846348a37009a0672030c1bd0339013e07483e7035d01360c4807a8067120c24381968047008c03484d6804b136c01084d4803710d42aa4011802209cc0cc4001947200944738a3b183e006c5208a3901060094000828711ce02a411082251472020c49780a303be15b451981c10d42157418981ed14620fec455851f147e0a6c149828b146a00cc17587ad0b8619c429e82aa803728e401288e71476307c51c8083004a0a1c5208221044a361c4738a3b000215b462a8a331bb239bc718804f03ae33f43d680470036290451c8933024e28c418a88ab07e2013200dc01b07e615744df896d0629013e11082251b0e28e4041856d18aa28cc6ec8cfb035607042ae801a809b0ccc3ce401b98d2171c04e89e11d5e32e414d82270d0a28ec35789911ae6370c39e8c951bfa36cc6738a3519460a3401986bd0f5a1de40c481bd0b860f8c1f988f90f1231c4645810512a20a546438c9f147e393c71e879b193a32c423187b7195a331c2688cc319ba1ef466c8cf30fbe33bc1b987e306ce1a243f3864f1afe35ec2ee8d8f0035009652082250049011e3d680be806728ec51e89510a4a1c5405983c50ef610b41ee8856804b29040008025013e011c51c8a3503ae290404188ad0ada28cc01985570aba156c56e83c103d628c41fd851f147e1eb41f1845d0f3a1ca44b68197062a067c1908859023e03fc29386f4806728e40eb8a41010624bc456856d14660134096831310b20fcc28f8a3f000a170c3d682ab0a7a00cc338404d948224bc5198a39078207ac51883fb00de25b42e183e3062a0c842b940479472020c2b68a330d4207ac51883fb0f5a170c1f184e5033500ce2be893c804b29041128001004a22b44f08a411472020c2b68a33018209d402681d7146a1eb422e872f0e521cc451f83f30b860f8c3ce896d12be25ac01985570ab616540cb8449027500ce1558573008e14f406a89af0ce2018416f80dd05d200540194047915a29041108a350f5a11741f9879d12d6257c4b68a3307c6170c002872f147e1cc40eb82ab0ae614f419089570ce2018416f831505d215f400a812d12ee216414e804f008e28c405582670896040c4d3404d915a28e4041856d14660704096855d10b201340cf8abb0f5a11742e183e30e52030a060c001013f28f451a8a390106085a019c29d12ed00964f088ad148228e4041856d1466)))) (q (q (q (ReplayFast.packedGroup 6 0x39606f805901ca28f451f86770ad228cc3e185f30d5227843a78891040a058431587f302a9039606f8059147a290451f86770ad228cc19880e519ca049c3a78315008d03966c38059147a28fc33b86850ad2315406781bd17c6001c12987851ae6122432b87b701be37643578e6f1bfa332c5f78d1101de037c2f98059147a28fc33b856914661aa41b1874f112203940b08a05070a03cc16240ef9d3206443e081fc81bf016451e8a41147e15a4519833101be17f407781270d2a0c5407d80ef0e9e1a0406f88ab0be619840a1c5a901c504ae0678ca300f503be02c8a3d062e037e6e289fd1406016451e8a41147e19dc3428d731b0e15a462a80cf037a28cc3548e6f1bfa28c45f180071bb2094c3c280df19ca049c3498ab7045608a448b865719461edc6568c3101263a6407782f481bf016451e8a3f0ad2315406781bd17c6001c12987851bb237144fe8a03148219dc3428d731b0e28cc3548e6f1bfa30843db8c3101be059474c83e51946274c66589cd032204aa06fcdc51b0e016451e8a3f0cee1a142b48c55019e06f45f1800704a61e146b98c210f6e30c46ec89fd140628cc3548e6f1bfa122466589cd0286016451e8a3f08c6393c71e8dfd148219dc2b48c55019e2f8c00382530912332c4e68d870d0a06f43c28d7318421edc6188dd91bc61f3451687e713fa280c51986a91cde00441f280df00b228f42b48c55000e0c1206fcd7b145237346ef8d51168a2c5c72b8e67150e06ec3b58ca9153627b47208a7d1be2037c34785111109050e74c819107c604ae2ac80de81df28cc1f180df946628f46f58ded156214bc424857d01be15cc0778a05079d044651e8a3f0ad228cc2f286cf08de09d2087c6cf08de05ea072c3e511f21eb206fcdeb1bda21440a1405980b22902027c04f198102f63198154814330c43df405f98ae001c072405984c60164518846f146222ac06f405980b208843a78a3f00be044448b80bc80bf028402c810f1466254429286a90d22017a087ca3304f502f625181c880b302842f28a3f0e9e0884095833100b208ac11486cd017a0284087405993c235d419586ab03921eb402c40bd8bca0534050c263126a28fc198874f129e04441108a0313fa0cac3558843136e17940e487ad096612ac258888d0946028430f8511128e065c1f689bf017a066a0d1c887039105ee1f884e509c10516448814500b5037e06f8a30828b095c384871681eb31c413b403f912200fa03ac26b18d22f845e6802d01820a02039c2791c81012651985c3043900fe35580f480731aa42fe817b032d00463a481ab147e06a43948843007228e401f81f1028a0e140398a3b06c628d412d8d2714fe0044132800503c6355402481a280e705141c281f1147600e43a488430e521f641b18a39146a17cc36683eb04b622a444d81e3063e2fa44af82c516d21aac03a8073065e07920a2c03f007228e451a85f30e521f6411087490e0626540a287d90e921ca43818995131a07c451d8363007e00e451c8a350be606ac51f828b102e0e4c46086cd0f5a116a145c74902a31ca40a841458d5605143ec87290e921c0c4c68837115a11fc5c0816083e308843a4870904ad00fe1108749046a28ec38482351476095a01cc7d90abe0d843a48729046a00e41518150807306ac51f8235035208ac5658363098a0d8411080390e92281418f8a3307ca050201cc76d0e92210c01c8749070a058201cc2cd00721d2442181a914de07c401f8004835725943a4872b03c5037e36781aa8043008406f427584ea28e2140ca3117c200b4140428581561f4a135cc6904d50a0665a8a2301b902ae0558cc1172e2a3c117427b8bca10e213cca7d005637c213bccc1146e001a13ac6b10a4509ce1f288870ef906fe0df8a3a800f001c6608b97151e075a135c26718e22e5c5648c5703ad08065198c550b8e0802027c267009d035606a8cb084d30354659404d81aa013203dc07b1961094e03d8cb2837b01ec026406f80de20120c4c06f100d03760378cae815702ac0c440c381560372003c007031102fe0618a32815302a405f40ef81de094a0cec19d19ce06f42744267800e03720dec04d077d05264b28148803b00740de42638e9e290411282618e5e09764b281e284b728cc2e185590d520f8c090855084b31d2c0ef425791220582008c0050021094e519807519061ce2127c7ad075a0fca0cec07b01aa033c06e8c69033a3152081c10315ae0522126c6c10d521a82124c3ef0335023e047880681bf037c518422f81561fe2105c385058907263d681c881a305843d683e101a107be02586f28347202c35b40f5886a130a073c0e701e901c60d1807082f7082c51a40d195de1df204ac083012a22ea015c0050a5d007e23c801f0d161a540f7802a803f11e400f8a3f045e05ec1bf80d1058108be23a80d10d161a440f7822504420b3c345867f0e2e1ddc394870b10de28d43d682a483df28f40d2c119044a0212068c47908ea089442b8119147a021635b81e680530694042401f8d161a5423c847512ca03444ee83a3003e11e423a81190d2a1a2c01480d181a2259433f869103dd05463d6845c81a304640a88a3f01a20dba0f8c04900a21bca068ca3d05ee12340a88a3f130a0464110874f122e11e406886730f5a069651a8ab30e16065c28e83e1045e) (ReplayFast.packedGroup 6 0xa44ca8999130228e40088c49092631a42e383b7045e32d457b8035152604b404a8041112a223442c81df033e002c4af869b128e070c24c861c808328fc3d68a3307ca1ae402080c6806b124c51c808d146604244488897147608d45a98035049e28fa084c7ad14660f943be803b03b104060718a390a9203e640781de81c71d3c51e8a35092628d451e84310eda290451c8119038e074c0e68935159e038c0d182d881c70cac01d832d06520964144402596b2171c35e8c57004900a651a80291682038c51980290ab228d435589351482124c51e8011108a14640904069910a065c3bb8b6e803328cc3558a3b086a224452989b91a6a29cc034801881c728d4014893501b628f452080858be61b342738084805324d401480d7947e005204ac72f0f5a158a014c029147224d451a809500520df204aca3309261ae41f28a41147a2bec51d843511221f0c4dc86e1012a34d40ff8a690aaa28c42108a93017e1eb41f984fb020d016651c8a3107f622ac07182350aa628f44c1805907c2139406b857f0b12160c09c815881c722ac2188a3d101e038a014c74f126a00a405cca3f04c100a63a78a35126a2904014801101f20404519811117c628e41b08cb902b61a146c38ce71ae62f3406186bd032230843db806f04a612246658bef1a22118c2e38c6918aa08bc65a8af700fe35ec2ed8109046a39bc6ec843b07ca1ae43b68e3d0f5a00d45498041110e0a8c6fe824f145a393c3f380b880830d8c51988f3070a0ddc2e140358f5a08d42a9837b04aa0f940208517110e36340ef803482230e541af8113032d042651985c707ca28d435c8c55126a38f46348ce70d0a361c6b98bcd1476370c21a88910f8626e435786e103fe34d46e6817d0f5a0fcc53485550f7e2f8c27d8c411cde080c5428b6b103e2a0428181070e9602fc6fe8a931bb202e41e081f70591041e22289bf12d602b2080ca3901fb203c0f340f99472124c218880f023208d42a9825506f60d843b6825906b100a65208a35147a10c411a82551472124c08c8029146a28f424986ef01cd00a6518808d038e2394546804103a607d43d6874f04da36344db85eb06922bfc592847b0051039e4c1835f029605ea00bcbcd195a005c624806e81cb042409d40df93861be205ccbcd070631bc0be820280eb10a409b402d979a01bc6568cc3175a35ec6c78c2b1b9a111c0be80b8802f28c40168be1179a32b400b807481af0fc411840c989ca170c124408f82fa023a05dc07b02c902666348bcd18ae08bc50f8a23013102e604781b28147082c12b409d91221d3c06840739c82144c03984970ed602742424099979a06240be408b952e010e720851300e602e4733854f008501ce28187eb0a9e393a037c0c30509016645580e2804b01bc5d64023926a003c52080d700b2298402c80231482003c51c8127147e2e6c502874f0cea020c114822b098a31241e080248047003c51c8a41024e28fc33a86851ae61d3c5cd8e4f1cde361c6ec805919ce37f40418175045208ac2848ca314663154262812b0912312453c80a30262332c32b8be103262fbc0038d11195a2bdc03f808b09c602640118a3d1c7a118c51687c30fce01cc0924099801e28e45208127010628fc114822b098a0164098844b0e9e22ac2f589e113ea00040834023889628cc50288ab0a4a008a012c44b03ee22ac01287ad043621a43be40938f5a26fa039cded10221eb41f880988047008c10d811e80b3003c05d40439c9e28fc7338e691cbe3984729830100e500e65198207129a02b200cc5190315003e0078a7a802f001c51b804e801f2904112800f002b1cbc3a7825c801f01640078015147628f451f85691466005c5cd86770071005e52081270221005651f800f147619dc00b89170029005e7278059147a28fc2318dfd1c7a003c51d86af1482005c6ec8dc30ad208946c386770d0a35cc62a80cf17c6001c1298165024e339461087b718621ef451687e7024628c403c8e6f0452216402b80190086125c06480cf17c6001c023c253156d005e02c8a3d147e15a45208a33001e28ec33b801719ca049c5cd80398e9e011a00bcdd91482016451e8a3f1c9e118c6fe8e3d001e28ec3578dc30ad208946c38c55019e2f8c00382530912059415640158e9e0702007c9351482003c00b8059147a28fc2b4801503c1005e02c8a3d002a28fc2b48a330072182a00ac059147a290451f83311462003c03c81fb03f2040401c80fc801f003c4f088d711561d3c0a1400f93c2003c00b8ca31b0e016451e8a3f0cee1a142b48c55019e2f8c0038253091232e435e81911ae6195c3db8a311bb200e42f98a331cde37f4656856117de10e40498b070055003e4f08ca31b0e016451e8a41147e19dc342856918aa033c5f1800704a6122465c86bd032235cc32b87b71462376403c80390be60a4451983311cde37f4656856117de10e40938093160e08a41158deb1bda2ac4297827104de15f407c8ae905c6084c09f838b0422005414382470466039c0078245058d00e600280df01ca016451e8a3f0cee15a44dc8a330c321d3c45587ad07e21e8439480390b1906460de8788809b01343c44165837a1e120aac04d0f09028e0518784829b225c4338286807300e451a40fb886e28ea03ac075146103be13d8a3880df01bc06ec0ab01b9)) (q (ReplayFast.packedGroup 6 0x28d435e819118421edc618843b14720054727804317c6290408c8e6f1946015c6fe80411c76092c009802c808324d46e28bcd018601bc1298521199627342208b450d0a361c6b98cb9146a1af40c88c210f6e30c421d8a8500e6111c020405784b200ec3a581a2803b24d451a80151c9e010c5f18acf1b8a1a146c38ce71ae632e45e680c30d7a064461087b7186205ac2b48ca3003a328c5e68cad009e05f200ec01d00f61a1c2b08af7139a01fc71d8dfd087628b47378dc51b9a11040b98b4500c22ac40458ce880871b6c073401d910e1d2c0684019815609f200bc4fd0069002e03589a08007290400b8a7b044a0054005801700ae27f45018225012a28d451e8a3f000600742b48a3b086a26e444886cd0ace17cc35580a702c61f0c5398a690aca14d408582ab01c202240f64003812a28d451e8a3f08c6393c0058e6f044a1a146c38e3d1bfa35cc5e680c3000615a4037825302ca00646728c210f6e01543438ccb17de344402c8225147e005c02b8095147a000c2b4801919ca28d402a8d2708c6393c73789fd140638f46fe8ca30d0a361c5e680c300de094c0b28d7318421edc3438ccb17de3444634800b06da010c6ec800b13c2005c36686ab0ab200ac3de85ab128227346e284350f8634d41f984fb0276083c05680bc808735ec62b822f0085016657b8d7b06d9006604a8a3d034a000e0058095147a28fc2318e4f1cde089451a8e3d1bfa28cc001801919ca14cc5f180479bb21a146c38d73179a030c100825302ca148432b87b719962fbc6888c5507b62bdc06e817c8007005c51a86ab1466156400180199466025451a8057002e1a5445d8dc5044a1a146c38d73179a030c100825302ca171c62a800b147e0114634822f196a1a1c32b87b718621af47378dfd1bb2043c5f1809b01d5000e6728c3d008e332c11286851b0e2f34061820104a605946b98c210f6e2fbc6888017012a28d4355800b00ae280c4fe8a330ab202142e38c55147a28fc2318e4f1cde17cc71e8dfd1bb21ef41ed85ab128227346e2816300b2000c634891702520062023cbcd01860804023408594660f946f58ded109221442e183f30f5a066c27d836a808b28cc2ac86ab0089007651d87c31372005c51985590039015e02b82250029015e04a8a3d00ae089400b8a350109015e00b8095146a28cc00585f3044a1a146c38d73179a030c02b806f04a605942e38c6918aa08bc65a86870cae1edc10b8be31bfa39bc1c38dc51862376406c809b947a28fc2318e4f1c7a090403f8bcd02fa328c0544057802e159c0058095146a28f40868095147a28fc2b480171466156451a8a3f0d562cbc022c23f0389006600b847508e6025451e8a33146a026c00585f30d56058c0018019122e048c1148233032a015c644804501e6097c5c54021863e1aac518846f0da623d451f81f3089a28c41fd86d308de0e5445581870e52227c010409b802e28c4369846f013d026629a813a812b005c238408f979a02ac1178cb51986026c675817d019501ae58489a6802f005c51a405b94661ae444e874b0f5a11743948197005314640b440178052005c49a805b1466019c2ae8017005224d402d8a3307ca1d2c44381410076077a033ca3305fa1ae444e874b164a1eb422e8729032e05b4085816880b728e4407825880ab2f34037827c8053005c673800b1ae62f340618dfd148239bc02a8a3318aa124c10085c704a60594610802919961dbc49a8d870d0a2fbc688876d189231a41178cb500b601545198a410016339c6fe8e6f18aa2f3410084931c7a171c0148ccb126a1db46248c690d0a35cc061825302ca30843b78d8717de34443578dd90f7a28b402c8d7b00fe176c4a08b45029e005202dcdc5139a005471e8ce7147e393c231817308f901663708be3179a087c0be40559472005c2a480fc808700245ac4029979a030c02340178016005c51e8887136e2c942f589e1075223142a280d0802f28f40b8800b147a124c6738d730d7a2f340618cb9032230846fe8e3b0dde03fc5208e6f126a361c073876d0f6e2f8c624806f1946094c00b89d30ac22bdc5f7807f00ce1f0421d8a2d1bb200a4020cb6b011e0d92014ce3b147a373c2208ddf168a010c54b8227088d002e51a800b00aa14441858a350052002c520804100aa1444355805b0e4e08d449a8011132a281c02c834a80ab01045208935002200a40058aeb130228d433e84750d1e098c38b8a3f00d608d41b18a01005201040058263147e28d4520898115d619f423a868f126a004438b806b1bb2118c2378be30d2a339423c86851b0e281c6fe8e6f132a016471e8d73179a030c65c86bd032230843db869b1466017c65185691a4e094c04c89d3195a00ac02a406b8d5628ec00c843511220f842b484b701ca1b9a02dca3b086a224402d4059946a002c06d4041946a002c0ab4035947602b406f400b808200d451a8a41001600a44cb8981147224d41ae8a93003a2bec06b401d94660f9435c8a3b066e10d44488d3500d613ec00e81c5017e29a40628106808328d41938035946a002c5fa8a31126a23d451f837f0e9e0162005c74f0052265451a8101146624d40058b25113a05b40a8400b926a1a146738d73146a1af45e680c319720644610810118aa02ac129848919961dbc6c38bef1a2228cc071876d1482) (ReplayFast.packedGroup 6 0x1564009801903722904096812f0d9a020c14882330e9e21642c0819f03de113c3b6823d02661eb429a85670235004e51d89b900261f0c0d8869513fa19dc19b83e5007e10d44488025017e13ec222803480ab1eb412c803b02cd006600c8014803b31a462a81d719ce033c1764019800e31a462a8a330b8e014c0678aa30086339c66586130326376400e8a3b1b861abc00c841a80a7033c5518269156d006600e8a3b146617ac00c8162803b28fc19384631482393c673800718d231540678a330b8e2a8c02182691b0e1af404184931c7a015433b8d730d0a30843db82290456328c4e98ccb00a619dc51984930039014e6fe81b5175a08e401e81d707d100ce51888eb00a610642ab803280ab124c71e8a3f064e118c5208e4f19ce001c6348c55019e28cc2e38aa3008609a46c386bd14ea04b411088591ae61a1461087b700aa01f465c84891996019c14f405598d231540678a330b8e2a8c0218ce71842361c3db8e3d04d22f8402981d70785014e518830d11d6106436d80990065013e519895114ea0112023c9650e5e205c1f983c6803713240d581a0803328ec00d86b905fa04d40488019032d011651983e30b86086451983e3031d00f606782b480472ac4030400794820894007822904561d5c003874f14622784027400b8faa002a003ca41024e003c4c389751482003c0238a25024e27443608225004628cc6fe8ce70cee005451f8e4f008a290462a80cf194601ec2448ccb13c202ec01e86bd197228cc231823f0e9e013c00381ae808b28f402240079ae6361c62a8be3000e0dc2027ca2707f616a40494047926a005449a800f009e290451f8331024e06b4023404f944a28ca023ca41024e003c4e886c103a2011400ec2fd164a0072022ca1307c5000e52082210005010e1348154808300a4134402d8b9e07b2014c26b04ce03d2012c83b1136222c0db401f846e202a00cc9010051004e4dc85eb02bd002e4f085eb0015000e3a7893504c2000c520801311620062009c74f179a030c00f820104a6059451a8493147a38f451985c718aa24d473786851b0e35cc0128ce50a6630845f187b7194632b44e98ccb17de34440098dc50059004e51a80130d5610d42fb8144805b28fc2318013126a29ec6fe8e4f179a27340b98dcd00fe2d64059817c804b0064520800312e9007e009893514f6290451f8019146a1a146c380031ae62f34061801f0ad20c7c634806f04a6328c0b28cad13a6195c3db8025002611c2012c17d019a33940c08ccb17c62fbc060802501ed00665208013126a006451a8003005a28cc2ac85ed092628f435586cd0ace08ac11484c5165a30f423a8011028d00b63a78013126a00643668a350d56000c2f6801f063e00b45f4896b101e257c35b8b6909ce30f423a8011065e265438b83f71896190c32489470c2a2a940cc402d926a077a00fc01301d9006651a80130d56000c2f681cb148224d400a8a3500261af45e680c31972064449a86851b0e35cc00c8ce518421edc00f846f17c600b46888bef199605f40048489009e094a016c013003e11bc5f180191cde33947278935146a036c51e856702fe118c71e8a7b1bfa011c00980191cde339472789350ace05fc51a80db147a118c71e8a7b1bfa1af465c8d871ae62f34061856900aa01bc6618af704a607a200fc9350d0a361c51a86bd179a030c65c81911ae600646728c210f6e39bc72780130ace05fc06d8a3d08c638f43668a7b1bfa2b7c5198c57063e02ac0c0817d04a614845f180dd034d00660098935146a1af45e680c3197206443428d871ae600b4020801f0d2a08041c38018808328d435e8bcd018632e40c889350d0a361c6b980411466080445d8018805b393c49a8013146a036c51e856702fe118c71e8a7b1bfa1af465c8d871ae62f34061802d08de007c737869517c628cc62a8201008a0e1c2e382530a4231a41178cb50ac2023a016c935002628d406d8a3d0ace05fc2318e3d0d9a29ec6fe86ab000617b45e680c31cde00b4020c013126a28d406d8a3d01f900b65198c55040201142ac85c7115e22ec129852118d2280c4fe8dc5045e02140c1401984a604f2009c0031472025c5208003147225d413189350d0a361c6738d73146a1af45e680c31972064461087b7002639bc51c8a3f1c9e00647278a3f126a1a146c38ce71ae628d435e8bcd018632e40c88c210f6e004c7378a41005a37f4651807b0912332c5f78d11013a28f471e846303e601bc0bb401998aa124c1008a3d1c7a094c290846319962fbc6888019146a28cc2498935026a0bf400e40199bfa00640ae402d948228e408c8056803b28f43a581df0f5a203c139805b14ea00ea009c013147e098a009c935002a29040098a351472000c7278493147a118c4ba89351b8a339c5e680c3002631540558253146600643438ccb139a28d42498e3d1cde1a146c38d7302ca30843db8c310d720f9457b807f1b9a05cc6fe88870e962274033807512020542009ca390006033449a8015126a37146738bcd018628d451c8a3b0eda004c00e806f04a6148466589cd147a290408c831f011a271473781dd1c7a1a146c38d7319721af40c88052803b28f42b480d68027371449a8ce7179a28d400e806f022e24d46e28ce7179a030c00e806f04a6148466589cd08821a146c38d731972))) (q (q (ReplayFast.packedGroup 6 0x28e435780070be600d46e189cd014227845c788571c7a0052001c9e1001e077c5f48005147626e43d686af000228e40038d730be600d46e18ce50d0a31a46c38b8f134e215c4fe8a3d1c7a0c7c5b48003000a000400780071ae6370c672868518d2361c4558be304d6010401e800119ca003c6348be304d6010c61087b7147217cc51d8b8f10ae38f435780351b86006a001c45d00121ca400e8197008609a403b8c210f6e007c0078abb12be25ac0008a390006004462b83e30b8608ec0cd86c50956129400b401f810e332c4e6801b81420056516801b168a05e2008c001147217cc51d800f18d2075c5f18619066e1c240194007800a00443d68001147228ec4dc80150be6007c0028011000228e451d80070419007e534842d16be23241d187771569001e0008a3913fa280c4b285f316be00b448783f3000d00760078c69000200a45518be3019e14cc62b4015922624342694011800a28ec0008a390be628fc3e78015041a004444f868f19e100460008a39147e001451d85f316be02e451f88c9000228e40028a3b002a08344fe8a03001e26e42f98777085a29a400e802d07e6004447b4015800a1f0c51d40118cfa0412003c0011472003c2d9867b0b6d00160008a3901b628f401783f30f5a00ec520802f147a0c7c0038001001e005451f850f005631a400f801304d2010c6ec8e3d1bfa33943428d87044235cc61087b7007e001c0008a39148228f4017802100060a4403c811d022a08cc14382a107e61d3c0748581170a2164025819f0442005451f8005063e076c01389fd1406159c5b2802504ae0f3c6b5838505e615f4162805100220944038403f9b8a0be4516801b168a250401ec9cd098d00ee35b80378e9e26fa00fca3d1482000c148802f03521d2439487ad03c6117435b801f0b01009e000800b148228e42b385f3004e11d410a8a3d006e2cb401784e70e9e227c39486b703c500de00080ae806b001c6fe402f800228e451985590d5200bc0018a33006a2aec3d685c307c612540cd40358002003c5198a390ab2040a00dce3d147a28fc72784630fce0a3c00d401d808e03ea009c001001e004a005ca410016000a00dc01d0036054a019c0010e6d00c60008222805f000461e402780022ec2011c00116b5007600e876a80030004001401d890a006e52089350006002c51a40078006001c51a400f801e000a00cc80b0075003e000800f1471002e0008a39003228c42f9800b01690066011801d0016006400d8221004e000451c800f0f861b342f286ab014e10d44488845040a0fcc44f8d1515a614d4321832f140607b42dd4027863e000451c83630e9e2d9405140238002036c51c401d8032001c00580011472003c51d835b115a006c0408a3b06c608a43a782350442002c0008a390726077c4b5895f0d6e202c0cf8d69070a0fdc0b086490c862a9200dc00100d900660008a3900161b3451980ef15be26541db8716802728e42f9826b17c614cc02f40118d9a251c1e581508017260c0088a3c800f009c000ca41044a0054003800101f9001e0ab800700020172003c74f000203e400086771482020c2b685ed0a02001c6ec801318ae32e46738e4f02321af46348a3d1c76328c06a8489199600644c189b70f5a278452080010232020c13f82590506002c1d48be9029a21dc462832b0efa0f5c2568208803337f400c8dc503d60cac0e040199ae6361c3428ce7009a30843db8009007a2eb44ec82e7004600da009c74f00021eb4009880f03b1004e33b8a3d12a21eb40ef8abb02ce170c1f180628003001c519800112ca004c36685590061004e5198007000206345188c6918aa033c2e38aa3033a09a45f181d7010e339c66586bd003a1e946ec80131b0e020c00c8dfd003628ec6e186af10e20b6c4a08b450c8a19dc6b986850dc627646508ddf152e034c29d8a3314ea052200dc0010e5e25940098291046a2d4c3a78242803302c400d40019482004c114874f1466001c00086a90ab2029400881df157600640908a6f0a32067c0344001800e31a462a8a330b8e014c0678aa30086339c66586130326004c7278d870d7a020c6ec802f1946000451d8dc30d5e0be40198dfd01fe19dc6b989cd0f5a25045a286450eda108465c88ff175a27646508ddf152e05bc318881d16d60d9450f81d717c60f940644001802617ac5208a330106001c11a80010067004c5198083000e00cc2108035007e19da000c74f045208ac26283c103ee00043ec87db1202006201fc74b076217ac12c805512d6257c2cd859510fa2cea01ac007003100be2f58013148228cc0038a75025e04b41cc802f14761f0c01a804517c61b6c45589f5007e0002022c007005e28ec5208035044231a462a8a330b8e014c0678aa30086339c66586130326370c6ec86af05f227344a08dfd168a19143428d731c9e28fc6c3801d00c900fe3c68102805f004c520812d025e0e6453a8a3f1466020c017803594ea019a017c85911ce08a4188804b030a1bcc01a87c3005e2e1415080b7009e0934350812103aa073c116402f8522004c017403580262904096808310b2061409783110e9e0e644738a750bd628cc00081f70db609343508a3103aa073c5c282a10b860124116818a803300d451940138032004c0038a330ab200d6081803b0089004e51980190d52) (ReplayFast.packedGroup 2 0x2436280388013000451c8003146617cc23a8022800f000451c8a030daa00c2001c00b000a28ec3e182210f5a000c00085671471000e001819f07e600dc0028a3b0e9e08a400c81c08007003c63480030e92004c134800119ca131c3428d87000233946b9800f18d2000c3a48013008630843db80051476)) (q (ReplayFast.packedGroup 1 0xc51980051476000451c89b9000e002428c8567037d00260008a3914661aa42ac8120800f001451d89b914d2000c5198007000228e407886a90ab2) (ReplayFast.packedGroup 0 0x1946a24d4520800514761f0c0028a3b086a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 6, ReplayFast.get4 done.1 0] = [0x804000080a000008081002001000004000004084008000010000000000000, 0x804000080a000008081002002000004000004084008000010000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x804000080a000008081002001000004000004084008000010000000000000, 0x804000080a000008081002002000004000004084008000010000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 6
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 7 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000080a000008081002001000004000004084008000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804000080a000008081002001000004000004084008000010000000000000 (by simp)
  refine peel_all [52, 75, 86, 91, 98, 122, 144, 157, 168, 175, 183, 205, 207, 215, 234, 243] 0x804000080a000008081002001000004000004084008000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 72 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 7) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 7 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 7 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000080a000008081002002000004000004084008000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804000080a000008081002002000004000004084008000010000000000000 (by simp)
  refine peel_all [52, 75, 86, 91, 98, 122, 145, 157, 168, 175, 183, 205, 207, 215, 234, 243] 0x804000080a000008081002002000004000004084008000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 72 ≠ false
    have hv : Q7.OrbitH7.ext p d 72 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 7) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 7 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
