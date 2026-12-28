import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21b42682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63ac5d8ab)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2b45288d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c72869)) (.fork (leaf 0x13a26c4a81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc8589310)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023f460881)) (.fork (leaf 0x1d22a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8569236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1962ac45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c457891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x124898)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1be35c698c7)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x101147) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x122894)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10613f) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45582b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc157b2f4)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10e615266))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xdd5b3364)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846f8a1)) (.fork (leaf 0x16625449883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da3ac668cb)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x105145) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744a88d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdb5af24a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc31853) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc568a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x123896)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea35469895)) (.fork (leaf 0x10c177) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xc4d82302)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe05b924c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da344668cb)) (.fork (leaf 0x10616d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c629451883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ba354668c5)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xca58d240)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xf21d439855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x1722c454889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba56d236)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c457831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd95ab248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb255d2b8)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x131832))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63bc758cb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd1d9c336)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc5588b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc357f23c)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xdf5b724c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3785f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239454869)) (.fork (leaf 0x17a2744681d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xce595242)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x5d03a)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbf57723a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b1360)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb6565234)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20230440841)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2844f88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd5da4246)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43a869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x15222414809)) (.fork (leaf 0x1622b45282d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de39c578a7)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e899) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12781e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a2334658c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2f45688d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744a88d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x120890)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e234466851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c460881)) (.fork (leaf 0x1722a452889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb956b236)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646b859)) (.fork (leaf 0x13a2444688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c457891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd85a9248)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c437851) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb155b2b4)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c69897)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10c147) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11e88c)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f636c6585b)) (.fork (leaf 0x10f18d) (leaf 0x134838))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12689c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16625c49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2544681d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5702e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c63867)) (.fork (leaf 0x1722644a889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d80a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xdbdb035e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc56891) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd4da2246)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43b859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11f88e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11018f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da394568a5)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f821) (leaf 0x145683286))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe0dba24c)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3544a855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x102145) (leaf 0x13a2540e815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbc5712e0)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12581a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x14227c4d897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd2d9e33a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa34c62895)) (.fork (leaf 0x105177) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5582b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc3d802fe)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x143856))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xdfdb824c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac728e3)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1be3646b8c7)) (.fork (leaf 0x20220430841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x15e29c4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xcf597242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x1762b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc05792f0)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1171b1) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdcdb2362)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622a453889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11b806)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x15623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd65a5348)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235462855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2c45682d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc758730c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224447889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622bc568ab)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe2dbe24e)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10f1cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224446889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc5a8b3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b45282d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a26c4681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x120810)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e460881)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c457831) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd7da8248)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346288d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x129822))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x104147) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b45588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11e80c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f636c6985b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f89d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12681c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x202384688a1)) (.fork (leaf 0x1a625449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63ac6d8cb)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x130830))) (.fork (.fork (leaf 0x10c145) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5602c)) (.fork (leaf 0x1762bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbdd742e6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c440871)) (.fork (leaf 0x1822c456831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xdbdb024a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd45a1246)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea35469855)) (.fork (leaf 0x1021e43b875) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d81b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11f80e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc59833) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe05b9370)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16629c51883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1da394668c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa3144a855)) (.fork (leaf 0x1f61ec3985b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422744681d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1181d1)) (.fork (leaf 0xf21d439835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbbd702de)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c4568a9) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd9dac248)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1d439863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd259d338)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba35469855)) (.fork (leaf 0x104177) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec578ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc357f2fc)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459833) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xdf5b736c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c728e3)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2744681d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xced96242)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x6604c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdcdb224a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15229c52889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba15426845)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4781f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd5da4346)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x19222424809)) (.fork (leaf 0x17a2c45688d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc758723e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c5b8a7)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe25bd24e)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba344668cb)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16629451883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a228448889) (leaf 0x114621440))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3746a895)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238460881)) (.fork (leaf 0x1d22a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb9d6c236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2444688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xba16c2a853)) (.fork (leaf 0x1622bc48831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd8daa248)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c436851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa25449815) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb1d5c2b6)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc2d7e23c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c4e821) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xdedb624c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744a81d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11d88a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe618c29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0x107607262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd55a3246)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43b839) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc658523e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3945a8a5)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe0dba372)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846f8d1)) (.fork (leaf 0x13625449883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102a03) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x103145) (leaf 0xea1541a815)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2844e81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439835) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644b889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xbcd722e2)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13a2344580d) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12589a)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc31853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14227c4d88f) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x123816)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa34c62855)) (.fork (leaf 0x106a0b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc4581300)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e23c4580f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f891) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xdfdb836e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac738e3)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x122814)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x79072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xdd5b324a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c234466891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023fc60881)) (.fork (leaf 0x1722a453889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x19623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x124818)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x14224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x17a2ec568ab)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e891) (leaf 0x146685508))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xe2dbe37a)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe021e7c14b03f50f36480833b06fd0f2e0ca81fa8793289c52c43bf831207ca1ddc315157a0c421dbca530ef6197c1db43b9887e297a1dbca5309b2271434442b7856e0ac40f6418f9152063c45743af8c6607ca1cec7d711510e3e4588b0f115d0dee0cd8a5486f3282452f43778b4a29421b8c46108750d7e2318a1514ad0d3e45c834e86b70e641bf8347868a0d1c0f6434f917a07ea19cc5a914a10cde427885303e50cd619e833903d90cbe1a1834103d90cae18d832103ed0c9e7718ef2851f0a3c6a44325851e351a18cc28f1a890c2e1478d4286130a3c6a0425b84b6316a183c25b18b10bb612d8c5685d7096c62a42e984b6314a133c26718990b9e1338c4a85cb099c62442df84ce311a16cc267188909b61368c2e85af09b461642d384da30aa165c26d18510b0e1368c26857f002c60f42b984f22f22157c279178d0ab613c8bc4855709e45e142a984d22e9a138c271172d0a9e1388b9484e709cc5c4427d84e62e1a132cb7904fa09945b542a584fa2d9a151ca4f09e50a8652584e2853f0e441bf42978bde17c453542958f9225f449e4293812207b2148cd5b0fb23572147cd3d000234fa146c83f108629aa145c19714a90a260318a54850f020c03d427594a61a3c56d868c84df2e7c5d0809284db308c1058c2484cf3104621814994aa052431c8a5684c730c45518c3284b7313c1118c5084a315cc52c40f9981e30345f18a9d17c903d607c8bf88017002c6048bf90496002c13b8279181203d45dc8bc917b6002c13c8269181203d46058bf117e62f8c5f28bd7178e0a1c5db424b979a2a6c5e740f597f22ebc5498bb080170a2407a8279179609dc5de8275175a09c45ce825b04a2098c133826d0496002c7788eef1659002e0058b3a8497092c5a4426d84da2d4a133c26716c1098e1318b7084a309445c0425b84de2e3a07ac27904ee09a4138827317be2f845e78bc917722eec5d88ba9172e2e24145826504b62da45b58b6516b203d45ab428b96f217045ba428984f209dc1348bf517ee2f8c5f2827f17b62f245dd8287974e2e7c5468ba084ff2f945f18bcd152e2f3a13ec27d16aa07fc5ab427d84b62d6213ccbbf042a2f0213bc26904ea2eaa134c27704f209a4132825b16f62df45ba8b6916d62d945ac80ef16ad09e61398b8a84ef09c45cc427584ea09cc1378b8c84eb09c45cd42739706000c5c242719722081c5c9426f84a209a45bf425184c609445b7426384ce098c5af426784da099c5a8426d84da09bc7778eed165509be0058b3884db092c5a3426984a209945b6425184c609445ae426384ce098c5a7426784ce09a47768eeb165109a60058b3684cf092c5a2426584a2096c5ad425184c609445a6426384c609947758ee9164d09960058b3484c7092c5a1425b84a22d2c12d82631dce3b94591426380162cc212dc24b167d0946128825b1dd23b9c592425b80162cca128cb410497293459e400b94922cba004c00915b2002a11dc00915ae002a11cc00915aa002a117c00915a6002a114c009159a002a003c0091572002a002c00514f6001a111c00514f2001a10ac00514ee001a001c00514ea001a000c00114e6000a105c00114e2000a103c00114de000a0ffc00114da000a0fdca4f1496299a0fbca4d149229920f9ca4b149e298a0f6ca49149a29820f5c00b148a00220efc00b148200220eeca390015076651a800a83af28c400541d59432002a0e9c9e50015072e4f1800a837f244c00541bd9222002a0ddc90f001506e63f58006836f1fa400341b38fce001a0cac7e5000d064e3f1800683231f84003418f8fbe001a0c6c7dd000d062e3ed800683131ed400141878f62000a0c2c7ad000505de3d1800a82d7192c00341698c8e001a0b3c645000d0586321800682bf18fc00341558c7a001a0a9c63b000d05463068002829f181c001414d8c0a000a0a5c55b000d05162ac8006827f155c003413d8aaa001a09cc553000d04de2a880068267153c00341318a9a001a094c54b000d049e28980028247144400141218a1a000a08fc509000d047628380068237141400341198a06001a086c501000d042e27f8006821313f4003410789f6001a082c4f9000d040627b800681fb12fc00140fb897a000a07bc4bb000503d625c800281df12dc00140e9800e12d400240e7800e12cc00240e5800e12c400240e3800e12bc00240e1800e12b400240df800e12ac00240dd8006129c00040d38006128c00040d18006128400040cb8006127c00040b9892e0022059c477001102c61578004815f0ab400240ad85560012055c2a9000902a613b8000814f09d400040a584e60002051c26f000102861338008813f054c002409d829a001204cc123000102460908000811f047c0004079823a000203bc0b3000901d6058800480e702bc002406f815a0012036c0ab000901ae053800480d3028c002406780ee000202cc075000101560398000809301bc002403580da0012019c06b000900c60348004805f00d4000402d80660002015c031000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa2a20cca5109b21062261ca55027606940d044a7894e2dda156c2ad1801126e24d8eba8983126c75c44bf855a300a137c26f1745066e0cd8bb2897b20bc52d44bb9d2e276c74c44b99b5e0c8c6d844b799ca1d0467344b59c0222fc70140ad94b60bc405682f28967348c13f8d20896333cc67a8ce519ce336455b8cd0895f1cac52b44ad86fa2a541c342f585ea296a255ca5b05f229fc17a44a9868e111a0cfc19f14a910761c18ac106f90ed645d88b714d50dc61b88a5e857f0e2c1d68386855f105c0ae83f285531fe4268882c84ff1e6452c427987660ed413bc5470ba109b620e8a5e84d304bc01f426794b6042c08e882a84c719c433981f284b707fc261412f825e188c5294099813202a40f640f59b5e0ccc6d8400b84c612a412d826704e230fc13682af0552002c134827704f2307c6068c21179a09fc07a8bcf179a303c6068b9f174203242bf8a5081eb2e9c5dd80f5179e303c2d68bb081eb2f245db8bc717ba2fc407a8c0485530aa45eb82bf01f22fb2157c2bf01f20abc5f88c0700163082254c49918d1098e63e8c7b095231ac1318c6c895309c461d82e7060e0b5e24c8c6684e30b5c25482ad180e09c41578bf2895330741568c0117f2306c6078a9f18190ab61388bef17da09fc139c26517a509c613282a917b1099615684a9095609c413984a704c912ae1378ba48953066c5da44a794aa2dd40328b72894b34bc0038d30894735a40028d6a894335dc1648d78893f38c44868e32893b127474789cf1d19127652d849d1d1a2744747449d94a63a342028e8e89373adc2148eb485733b4c11d8ed480133b6c0048edc855f0aa45ee82b9033609dc5dc42a9855e126c13782a88937066c5db449998ba296433a8c5e8413082452b419b975e15245d84197981a303c30185fd03f5027652a8197013a066a24bc8f511de29aa24ac42913d61112248c9c31371123e2b184cb098511f62da837688f715842b181f288f327044dc4477927a2c3449f42138426295a239c07700e60792220c44114bd11ae48f892103e5114e3458a52885b198452c442993f2114c52f44218baa04c420ac5e103f5101e1fa83f914d10f562d38a508777115410e81e684b3070c03d41e9878e0f140f64185907a211c0fd41318baa04c42e84151843607da0a7c08d01d904f62ff860114d504a64bf897b12f225f40fd85f90bf629aa091ce73130239d201fc1e5151207a201ec5230b4100ee36a86d114d500e636986d914d5008e0118a2d14b100d63f881f280671d243a18a6a8053233c46481fa804f2a940ce40258e8a1d3453540238052008c09e8035077629540128029004e00e401f803d14b600ec5298023027a053c52f840714a227141ea80350066000c0ff83150622108c3ec812314a2294c23582588247048c2088a588247295c5288a5b07aa048c57d863302a2294452d83d5027e06144948975083607ec09488ac82a307cc28d81fb08ca1fd441781931059048e52b81230f222962091ca5114b60f5409f8a5702a2048c0908a0f0e5505465288a5b07aa295c2a38a0f115a1cac4b5818502a11036495892903e505460a881f2879b1fcc41643cb993232ba0a9cce5043e339a0a7c03b14a600f452d89c514aa04f401d8035006600fc01c80270052008c0a7815314ae0c541dd831108461f6420a415394aa294c528842908e6054c20683150622108c3ec83ca829f0094011813d005200e4528803d0076294c01a803f0006053c3bd8a58829f294452d83d507b204fc504842d079a2ba4094814f11650f3650488ad0fb20c521e4c7d7030f22cc57488ac827b009401c803b079200a401e803f000607fc210813d14b6294c4e28a51082229620a7c18b03f504f65288a5314be11ac52d83cd080e296c52989c5121a295c2a3813f14ae294c507838f1156049c0c5818703e607ec319813d0cb61cbc0a78688830b296c0c28189105904f65288145027a167a23ac6170c1d11c6750822f1d4510a63bd8a58884300ec529803d14b600e45288033007e000c0138029004600940ff8471084210a45138a588853297c4e283cd04b1108601280390076294c01e8a5b007e00a42038a5f144e296212cca5914aa294c52d8a510aca106409c8429154a09640ce841708460edc32f876d0246053c0f98929084110a652a81a106f605240a38423082207ec48b842888e729540a381a104b229642b2865f07cd11c63bd8a5888d71dec52c446792120e3a232c381158e0df2231cdd31bd1117671e82291c7d109e760842688b30ef421d44399592110a21ac73514ad10ce20b8310885b2174432837c8853062c20d897082ab0554765442782aa3b22212c97b12f229aa210c7f3137110762228ab10875106e52d81b3037220aa20cca510ef615942d1418b94b6062c0c6882a8823294c3bd8410882b249c505862d12d5104632f816194a61a2c0b08688881b103452943cb92da2c844b8413f827e0f2c0fd415382a6294a203c40714a1103e2b08518881b05ac0b48686881718740fd4409882e0c4a203c3cd07b629621ffc451038a11021e5ca5b079606dc41543eb88a211021e5c13f07950fa652a841706f5055676282391d8d054e0a981550d0d0f9e583876c87b30f6452843db94a21dec2b285a0879b23b41e641a1834229521ecc5a115da167a1eac90111da)) (q (ReplayFast.packedGroup 6 0x14ac2ef877b06ed16964a0893f0f92168e30f81fa836724fc0d989388b43246c48e81f2885b05745298775085a09ca2cfc53b0e7a10d621a8afb0a2916764be897f03f5009e52a802706f5010e15d80c10085053e5288241029d095e127825714d1166e140827a8b330104060815b09f1165e52f845107fe11043798a568b2b297c22881cd08810ffe1ff8a5e8b231e4452b41cf83a2073c0f6408194a2090404080ec8b1b0f0c1e081ec82f305e4553817a8b1706940d481f68b13294c120812b02f5010e021816509f114e62ba82ac859b0b3416781ec8a6f20f41918a5a8a67395c73442ed9c9a38a417645319c0a385a293cddd1bed147e6ee8df089eb36d46e542918522367a26dcd8b1b3d12966c58da48943129425044b399d63402253cceb1a0d128e1748cd4893b32fc66a449b997e336a161c2c3195d017e02f8c8a893331c4645448f80be321223acc7119090c2618485391c0d0c2616585371be50b2e16585331bbd0b2e15285311b990a9615284b31b6d0a9614884a31b410a4614882a505960c246a9429185223632152c475054a149c68c447588de147c681446f88da136c676446d85d2129c66b42e985d2127466042e98586126465842c3856e123c64d42b780be0ba46434287840e004c197828680bf0b641618c72806f003c00681ff00be0adc01b4327945e13d2173c46f08d9099613282e684df09945fe826f08ea305216cc26505b20c9c5ff447188e2126a2a5c54b093516167388e7e8b0739c473e45819cde39f22bfce531cc515de7298e608ae7388418c456d9bfe384a2b3cdfd1c25158e6ff8e108ac337f4708455f9ba637aa2aecdab1b81156e6d68dc28ab30bac6cb428f9a1a0a3a2abcd0f051d15566718cf68aa7338467b455199c633e22a7ccb71995002e0058ca6860f002c65242e797fa0b62132c2e704ca2f52173cbd117d50026766800885af3b3476840bd817a323a13ec0bd1919002e05e800b192109c613e8c74817b153c16b830705ce02f41388c3c8a9f09f463c454d84fa31da004cecf00110556761815489373ac424d44c19d5a1302238ce8b08e1152e7448470864b3a1c192449f9d0a0c9218cce2f06310c2e716830a88bb38ac22e849f1c6d117622e8e428a7337bc29bcddb0a673724298cdb309673674251c2911b110bae6ac82ea85cb355c17242df9aaa0b7a250cd5105950a4618484a10946353c1488d5e8947128c6b644a1894235ea147cd1f051d0aae68e82aa854f346c15344a59a2e0a92184c5270612129468a84b31a4912962528d328a4f33fc28fcce909b7334c253ccbd093b32b424ccc97091f320c174c2c318dd0b66609826e858711d424782e905b230d460882c2891f1264630447597f60c9e5e88be683372d940cd42b996c6066a004c32700120ae476c400980123b82193c32708ea0ae476b447580123b7a238c4711d3e127474a447188e23aa2192c3251d3a1274749432588e23a9a18cc319093e38ea18cc45d1c8d0c2e185849f1c710c2e22e8e4485db0bb424f8e3485db117472042eb85d60bb41488d6685db128c6ba42eb8942360a172c2e505d60a446b242eb894635ca172c4a11b010b7e16f82e50522358a172c4a31ae10b7e2508d7e85970b2c16f82911ac10b7e2518d6e859712846be428f851e0b2c2598d2c8597129469d42ab864a0aac2598d2a8557129469c42a786320a9c2598d28854f129469b42a586160a942598d26854b129469a427d84fa0bb405e8c3905c909f624c8c6484df09bc17582df059630da137c49918c5066e155819b04de0a9c13e82a5094d096626d804f14a1026e103809b04b1049610581630282049203dc207010201ea05bc207016e026c03d444383fe123a09ec20b08e904a64bc897b027a04a201eca510ad600f2207c207081d097e13f825e82ff29442d18ae5067105f6529817d154205fa21fca5f08862b2c21f43e787ce296205ac2150169146e2218a5e887710ec52f4445888a297a28cc73314ad145e3978a568a2b1cc452b45138e5a295a288c0070f4d143e3488a528a1b00043dc450b845e27a211cc2391439124e00287ee847708ec24940f181e22942284c5a114a1141e2d18a508a0b08542af427b800209ea114c2291229140e41a8a5a8a0320cc52d44ff8416049227ec2230c9d13ee103807a81d703ac52840ed81da2942079c0f314a10bc61788a5a89f307fc01b419d833a2952177c2ef14b5055e11181568333066452a41838306294a27bc17d14a501c6001807082f305e452941818302294a279c20b0c1d08361068a56841f083c52b426b800e09aa108c21114ad0be617c8a5a85ef0bdc52d42f385e6296a278c68714a513b63478a5289d720ac52d44df8d12294a25fc82d14b510f64188a5a85a710f452f42ad840e1462139c76d14b101464e684291271013e028804f14b6137c52940bd85a602f460b8c19181e303407c8273017a305c60685e7181d09ce528810f17f22ff45f4827304972f340618bce817b12fc1568bf904960ab45fc84eb097e02f41398beb17a20aac0cd826f054e09f425382a516c62a045b244eb855a2fe425f8a5117ca2fa405e827284972f8c5f4824b04e502f65e680bd179d13a670080291c0505ee0bd8a5289c7031c06281ec89c329443bb852f06ed133e1cf88e90701131652a81630282) (q (ReplayFast.packedGroup 6 0x64c0fd471f94a6132c350471b8c3213ca235c0d3109e1f5c23543418a4a0d02128c3b30711030e061825114a11c663e685dc87530ea42bb47178fea296a032c06514a901a6034806b03cd1c460918e768d37382422ec69b1c32117201ccc9300723252106c20d14ad01d6039807703cd01b6036807503cd1c0e528837715b60f5237dc6f10dde07ca37cc885111224e20b5c16b03f51bd6700836f1c051bb600f801d022215a452846dd850a24f236dcdaf066236c2286c5a10f7e1432235c46b0f8a1432298c53105d900d63fb80348303294c0c18a83030103c60788a508db318844e18938816302c40fb46d394ae333c25b86c999b233ba087ca5117ca043a0a8c21902a11b1e19d8451088d0106528839514a2030402046c58c3a24e221fca5f08c2071421f46c394ae16940af818e8683217c2a282ac85630d0414082b104f512c667a84b1199e3362360c59d12e51afe14082fa8d7b132c12d426f84de190c0fd469199ca1a4467342f594b60bd455d82f28d77383473c8e1d1cd60c2c35cc6991cb91ade20b828a8d6b2aec1ac46b3825e24da142c2850f9e296a358c35d15160d5a357c791095d1ab603184328d5724ec57a894082f701340bd46a98fae1432095c12b0482078a353c24903c513fe09a84fe8d4b022c1ac44158bbe105204fc1e3013e079a351ca5b05060be2350ca530c42270c26f459594be1a841e3859503d11a8652f84510a3611140e4832e8b2b0cbc2ca410f81f20b640878bf88d0f0cd4317463d88a20d52307c0bb14a20944139458591e623fc53544bb897639b42c286870c1d09c615c8c8114aa294c636864f04e2322464e45738976183a1d4c3a90ae50bb631e83a905d911761d4845c8a9b0ae42a644a18c6a128216fc63505bd11be15c819b08de341a172c63505c9156631a855884fb0ae413e469f857209c202fc19b0572017a05ec2b901790b2e0cd863505720b2c6f8429183360ae431a829089470ae40cd84a288db0ae40cd846c854b066c15c8635054a372a247c19b0572123a34ec19b057211bc68042c38572066c16142b78572066c15b42d98572066c16c40f98572066c07c42e98572066c1748cda8a9f002c2a7454b8976152a238c4bb08e10c9625d8324893f12ec24f457f8c7a15fa2bbc63d0aed0c2e1d4830a86330ea471183188d3718f472746998c7a394234bc15319e51a564dd89bf14d51a463ad875703f503c60798a7d01e11a3e209814305151a3605781f68a1f294c2878af508a51a2e672823719cd1a2629f88ac8ad3303c2f38c0c84972f345e7824b0ad22942343c1231cf11a1652984cb0f06137a341c19b05720b0c640431d863a0c7c534468186560a6418b44c789ce131c12d414f94a201341d1814e8cff12e46d1867d9b0a363a33dcdb91b7612e46c284da8cf3144c58184ae8cef1bbc52c4675870e182c16085c8860f122c52f8a2714b1015e3e2893880170ae4183867518fe195402b800a8ceb09f400546558c9e31aa31ece49125a392a15ccc31025e30ca0cdc63d0336096415c463d94a618f40cd865514a2137415c463d94b60ae4029819a8c6b18d431e8a5a8753389c71283a90ce70e94528405784e202f2011c057004613e20dbcd9b1b45043e607810f181906360db818d115519be5068a15088916962eb81050ba106e652d81fb0b4a1f240dc85028bf729442f084d50bf62b8c283466d8bc6179453545fb8bf62942335c5df0a76176a334c5df0a76175a333c41307e5103e2a0840e832712f40c984be84f70a6c13d4665836e063445643a592020e9452d46638bd617a453546618a8e1cda04bc32903ed01f604b807c8cb7399c73b4659992606d464a426f99ca1d2c6734265990211d207cc26501f209ba0e5c1cb14d5195e044858a8cab0ae4027819a8ca736e4328cd8f1b4503b664986cf192900c6078803101d9193e64981ad1929192e1a78187071e1f54325464d869e061a325c53d03f5186e529861b0d9e13b2324c8bd0a7a22ba323ce591ccd191665d8cc28c8733943a78ce682bf14540af84ae8c831f344e081688c7f0b1c16081ec8c7b352c3e78d4c875338941d48e268c731ce431c463b8c3e25fc49b411794ae1cec08b4111981e3034088811303ed18e639f8a6a8c6f37e4706407d80fa13ea31acd4b050a3532318c0610b310a7614e827a8c5f0e541bf462b8c3207ca086c4df021a13b2314ce6b1cf1188e1d984ac8c2b0da40fb460f8a96127c0aa84c105ae109c004460d8e7a07ea305c383158a0dfa304ccc319b1181e36b84f0879f12f4584843c831f151c457818f079e175a302c52d113505a649c81691281180e26b84bd023e114a264c4c904b517fe2ed8ae90ba917f652d89c102331f3425f81190a0517ee26a85e107a917e64e089170b9d17c62ef853d0bad17be22882d28bbb296c26c89cd097d173e2ce85a48b3f167c52b45cd903620644a045c9817e03040f6420f94b60ff402682f0841b0834552820e8a3302fc060858c822f18b428c4115822e045453445c593ea297c21481c508810b360e681c90599170e266825a8b832944094859d09a605fa2deca6b084a272449e45b18cba19640f945af89a2096a020c041029d020652880bf01010516095815909fd04ce09981450bad16b632c813c8b53294429585df06ed169e2bd8a5111d6) (ReplayFast.packedGroup 6 0x1fe03f84fa908f2f8c5288bf90ad2128a422c84514b50e3652d82b3071a0c7417b47a184861e82329c6531045211617c8a8305ed18a62c086b90c5215ca421c4d5097913de11f84f6907b18cc38d46118c22189c3da4839940617e241ac24707561e82419c34706f914960f984f58a861492148c291054a13d4418c4b91b09146e22d844b0a3520be26d84f48f831f04354482d8f96250a415c4a10966089e672822719cd20a65138a58904f134c2f0817e8fef294c26c89c502c11fa62a480b48f9f243448484ac8eff1f540c34755882a05fa344c8bd0d1119ee378867a8de728ac52c46539b36296c6c384b90ca519ee2a2875485bb0b740be463591ee1f3425f45ef9b3636446d1867a8427085c109440f8a46103a260c7cb0fd1031e063874114b5109e672823319cd0cfe57485da8613297c19d85ee839708540fd40c782fe014c3a080c706ed06fe0df81ca85db151c50780b485731304213419b867e1f3c379877f05da18d40cd82b90612385a147c33f0fee0a3a25dc7f709751a0e37987cf0d0515ce3fb857289eb0cfc27a446f8f9e1bcc237455f867e157a231c33f08c5017e3e7805e85970cfc3e786f30efe0b2a148c7cf0de60a42251c7cf0de6128a236c7cf0de611b2247c7cf091d1a763e786f30d390b0e3e786f305850ade3e782b681f31f3c07c43cb8de60f2a174c6f30f9e0ba22a7c6f30a9d002e379800b196e33320aac7f702a9109e3fb842690470cfc6e7481f8de632d240ec6f31965206e19f8dd0888b297c2228ab305a520662b284150b55202e1bf8a99070d183639d860c901314bc3bb8a5b0aca105419c84e100a6031e1d282f0806f0114063803680bb011402e480789c60df2107ca5b0732083a152c6f3067e1f3c6cd82a4900b054c66747ff800e29a2359c12f12762c7435947fd99e232ec24e47fb8f0213da0bdc9c114b61e044e1817b14a5132627384c8894f129c15342ef957e0bba3fbcebd14223afa19fcdc5067e371a258ccdf09611fbe5138a5e8e830ddc56e8338844f1d041138a5684cf296c133811d16221402119c237046607da379cca9038e32aa34bca5719a2337434b41c794b21bcc0e38a568fdb0e643ee4405880a1fa217ac04b06420bd23f5c6b91cd51fa64be89408fcf12cc250405384b2014c52947e592fa1aaa112cce5044a339a3f1ca1f144629aa3f0cc0f181a17dc2fa8a6a8fbf0ecc05d83808fbb0ecc05d83848fb70d241be47d3882e0b1418647d191da0e941c342d98f9e2fe42b482b6821f1f3c16c810e8f9f2f340618bce8f47331466c87a28f8f108c6d347bd8fe61fe40f947bb938225023dcc6e50dce07ca116c32b045a0c7216cc56905b11ede40788110a111ed633884f28f6725c458789728ea3058c0b283468e8f187423b438d871a1d1a155c2a719de3412039c35500e60d72153c77f054d0a3e3bf855119be0a3c67985591a1215741558463084615846d383a91b7a16046e887510ae512863bf84a08f631dfc15545578efe155a3d7c77f051d0a463bf8290854b1dfc1524781939e1e0452d47ad86460bca02ec0c700ba13e232bc35d06b20a0c32b47ab889211340d547a9889a08ea02cc05900ce08221eec14707b91e9e032828a8f4b294447b84d90a111e7e490871a8c8b33cc25884b70c890fb622083ed07711e763cf8b1b0f391b5e64986d719291e8e0a98cee82d704340b584ec8f43113c11d479f90fe21ec49b479d90fe21ec49c479b92d62c6c4b640979b5e36c407a80968f33132c0f94795800a07ea125c24b08e91e4e1958408843b087410b8a688f1f088c195478d9b5e06146d84789883e018c18647858c6613ca3c0c4051386294a39fca510e7e2b6c2d4477f9a26091468840bd817a320464445c38ade170a317c33b0c5d1df631087cd0ee724dc58d89388bdb17b42f981fa8edb023412081e3155e0782375c5470b49116636f86e90dd6295c52f84610676122422c476394a61dd4350475b92762c2c49f47598aea15e40f9475780c60ecc18641ab8356069c53447558a460ab205ac8a9162a22aa036c8e505920dfa034c06d00ea01a405a47519bca39e46fc8e6b1c1a1cb435c474998da12645298c9d193e193c63f84748e870acc3a147458f2215942eb47258076143a390ca5309a61d222bfc7250e41096e12d85c30afd1c8631687210e891d36144828a8e93041c28744ef89de0c323a3c39714d11d1620a85da8e870e441c3473f8e7e2942391c1390e451cfe29585df07a91cd6672823319cd1a6622b823a8aff014c52d455593fa08e22a8c5550aa233946738cdd19a22adc66741398a0e04e428443e787ce122c52f41d59272075449e424b97f2092c07c45779b5e36c425c884514b50c6618c857e85bf0c642bb42a7854e0b7a13ec27d194102f605e8ca28aff1a642bf42eb8d32397a172c2e50c6a0bac6cc46e385ca3652211c2e51b250c2e70f830a8493108c52a4245848a294c124878514a114363e9850c88d70374235468f82c61a3a29ac5650f16178c2ea45258dce149429c42a98552296a143c00d050d0ac61e082b0879f0f3c52d451d8dce14d428e85388933153424c43418dc60d0233cc67914ad064e4e281928e67297c0f482d28e631354280472f8f9a296a396ce1d06151cae4298543071d1ca6201823a8e4f136412c82f08e47)))) (q (q (ReplayFast.packedGroup 6 0x71c0e289988fc7245c169841d08961aac534897912f6167400385eb0fc5263e4c48a2b058a122450786330a8e1e44513828514b627344c7833b095a24341d980b50fae1d6413b8995066e134407e84bf10d526660af8515132f04cc0fd49958a8e16945078649031e167430e89370852107422281c70d851d1e50786330a8e1e4405a839d0fb21d643ab8746931f122405283c70b921fb23a3c5470b4a283c3248746931328ac2448989014a0f1c2e487ec9313289c52b81c5091225aa034c08700d1261e24480a512b70f1c4ad47478b3a1d1c0c74985815e05424c1c77103aa16f2444c97912f622224bbc06500c617424b9ca030b4125c63ec831292d70d4c1a582d292cf330c364c6c909f520d61fe82ae87f30fe441a42658932099440e49658c2e24e213bc79104ed169e52885710ef6169c3d1859c900f0ecc403495f82c607b2021c06100851b5636a803b0236047c114c3b50451256e2e4835a907f135c41f883692b3122c5138a5e92af33bc3d8494d8e961e54119470f8da61c3c21a493b8f02245c43d493392ea2bec4b8489d94ae283c44e416792fe059c23b493194a213542f08506925f15944004435886a295a493c4d50a0d24966de855e92472f8c5288bf9108e15a433dc7e7096e1a72251c69d094612dc3f34189831219ea397c72f097d24863e6883690132024528491f812e08543c647a19b3612e43d044798f7a11e213dc2c104f521de2b088769233071c374843a8d8f071436342fb809a0bea48ac9c712f22502128c0bb04a1244e110826a91471b8c6d341d191461e3205bc1d1016d244612687a88c0b22f430241bd837a1742487c42514d6271c49e490b94120d7c1f5489b8a5622f444d48d79152157c46b48d18752234240dcd9b1b22206c6d18d85097222422d0c1f30b42186449c478f8f8a1aa2107ca5b0576083a20ec42913ea0b4a0aac78f03f500260aa8008806f138c01b841c920f303c2f68c0c87af0c2456783ea87a30f5c1e8843a92072b3c16949018566094247ec0f908e923d66de881e91cf37b428f47b586760e4440546ef868e0dc21f5c33b07d50c0e52d82b3117e0e44181462588a202340f3461392421bbc30986250f690c2e185831891cb361440d447f9976330c24d847e915f37ec7064229892e08a240dc4a51046366c26d469d997611b43f388050d3919ee07e86fa845b08b4115831c8caf15ac33d441d87660d1c20e43038606211213dc34504f518460fd834f0a09155e1d186568a1b24ac372861081bb034c06e850c85cb155c17247af8f5e0b922acc5570ab10b5e3d7855882ab055416b455f9036157a454c81b1bcd207e40d8de484fb09f440f40bd817a207a3d8cd0b0f61207664f881c87ab0f5452840c7818e2942413c8e9121a23e41628386900322bc52c47a3904e294228dc51b14bd0bd617a8a5a8e830b2440046e1923a1b821cbc403072d1b4e4548a5884cf1d04528410b8216099a347c68f14a918ce377891d0c6616b2151c065054512ce3d186d2894312cc25048c3881a230a45ac4510ed9227631986ae85fb0bf418184ac8223303c606889d02211fb619d83950c151d763c888a88d5f295c2a386ae8cc3283c3198660829b1ecc0a684768c4f189c0fd859d052a05343d9462792fe189c3d942bd825208a4212405d857a017204dc085013516263c885a4812b294c0ac858880ff031404a807e82b7056c0ac81ec8d3b1a7425042dd85660e643f68acb0fbd01760ad805c8413294419f84150eba05fa035c20900d6084216dc2db05b9227e19d88b48f47227c3d148bb9bda37d2237c34f0b3a22ec0fd429f86760a7a153c46f054d22be36f88ae91c727043e6893890ef37e443b45018a022c4427548e18ac6236443b48df8a8e283c33485d70b4a16743d989750c5a23763ea841491b7378c6f68df491b337b46fc433f882a0cfc21048d78ac223566fc88d387523834468c72d1197399472a81230c51231e14e80b491871ef43e081f291830f2c24d44b38946054c25948bf86761d0a45dc7d50f96124a138c27110391d263a4881c904736ec41144e191e2138245ccd8f0f41227e44f8cee85f70e6417d48b587220e1223dc32b05f50f5620a847b07a9223e6078c0d111e0442458c1a900e122be3bb88a9960209ca452c59f022e07ea451c223012d22863368740913f12dc668483d907a128244ec0050bd9168e0c1812f12710a460cb829089ef168c23b41a7834e13da44cc2eb1cd520f642084b28dc31b8441e48979b0e296c6cd84b9105d225652a8c810c9e11b2443cc6d14a62954640864f110d1e866d1889088ff1b4c0a98cee887f34243d8439788fe0e5c3d040b18b1a10fa024c0490161224e64e881c8d470c6c35148919b72208a447c2230bd9222614b859c910f11d41e54885839207340f6440f8de2103a43dcb0113711cee4e08917160226e227ec62d12fe187c39d84fc90f315b443bce0d10eb0ea439686288d7736f42b0881b075237942c08df90d7507960f28aa103cd218e1e58cc490830f2c24e45779b5e36c42bb884114d521866c88da290bb36e44118de090b3204c6c248579b5e0ca46d845ef8bde208a42ac7cd0f7521462ce89709097100c5344849884e001413746d3998a1b4a35dc6bb0ae51ff61538cc51a0a1b4e66786d319b21ff227dcd05054d) (ReplayFast.packedGroup 6 0x19220a1c38f0e5614f40f9859d029904f64868386822b29442b2877b02c21d52043c33b058a25644e184ad121a021c136835f0c92058c1cc837f0186010c41a865f031a26cc4d781af038a10742358135098e055c162895902c60b7420b89af010e270c256890d04da06bc3a3865f07320dfc06189b3038a10741af8649026a131c235851b07620eb41fc818d0ebe1d842d285490a8604540f98143027a05241094157821a04bc30b812503e6150c0ab41af882e0b144ac89c3095a2434043874714ad058e52d87cd035e058c19d41af94a223dc4d985dc82c7296c1628959138a021c10684ad04da24341af816314b61f344ac87910a8e18cc1ce899482c7295c2228450826b167449f84c10815021e162895913860d2432f8135106a021c52b8445085206bc4d7895906920b1409a8087073212b41d68a57088a09b4230844f0852117c0e2851b06be214c427818d022a058c2a488a70286084c0a489ab0f35058e4ac82c507320dfc06184ad075a243402182dd082e270c32f818d02ae082c0b18125028207cc1f9812f1366287c51183f5080e24fc2638257000e16743d384250bd617620d7ca510ef615941ba89af0311064634281f2831313040c4861d12fe24fa0c4ca510aca1d540fd84cb0e7e0cdc433896482870c7420382f8822b2564162839906fe030c021844504da10a40e2835f0cbe06343e680510d5604bc30b812503e6055c29e859d1366131a043c9af0a8e1e441628959026a20d41a4826d06be213c4e1865f010e0b741d9880b14a21f6c1cd877b0aca183c4cc86fb083a132c0bf816107b216fc3aa886d028602d2043c791058a256409a8835069209b41af8853109e270c32f818d010e29443bd8565133210740c487cb10da219c1bb85a9082a187408a418994a215943bd85470d5624e4362861703e6132c0bf850f0eaa178c2f281d30322264405a81dd143e29aa0abc4ad06b6243446385c882870644355411582d624fa043c5470f222564136835f058a105c1fc8399008612b41bf890d0762030c05f80b512ee175c3ec829d0626169c0f68885063e0fcc4d582d305c20b8c225838d022a08f40a188df01d6021c0ed84ff0f25050e0a1868f0142067209ac9af14b61f341a4895910a6213c16289c302ae296c1a4895904da0d7c1628547026a202c10688f9083216fc3818536826b151c3c88a5b0f9a0d244ac826d06be213c20b82c5138606341a681c70df61dac169841d09a2112c22780510d561b14097813514b6243441384ad0832106c2dc8208826b02d42d285d10bae25dc3ec829d0322062420484ef082a07ec25f83cf06520ccc19683310762294410a88f903ee2604534837f045606bc09a85c8869b151c3c88a5b0f9a0d7c429884f082e0b144ac89c3069206341a68a51095a243405a87d9053a110c319875903e6262413c81ff09a21cdc07e8885079e254c25f841d0b99055e52b84450852014435586c50c2e1f9448a875903e613443aa820d12f6296c3e689591386197c256890d13660aa451184c7092e055c2ce475594a21dec3aa41578f1614f42f485d6826b04d40ab434d94b61f341a6477d939a1df2098c5d502622222034c15100d207da2e9c5d915e2174a0fec1fd03f200fa381c7d901691b0e0d881f6831b06345138a5e849f016c1884213849e084a1cec39d0eb119a648683b30d8515f6110831c868315f41a04525866e14922e0c79104e5169e0b2895e846b05241454231846a08c40fb45378766018c20b830c84cb099428bc655112511f6319865703e50dd6269817f0236143a1a5c5c1025214ac38142198a26145c5828a5680f7073403d420d858a188a0c6c18d0695008e221834f00c2295c162838f0a9214f410681fb08de086410d80050a6e07dc01183750865110e30e897f12790d3652d88f7136617720c6c4890319037652885650ef603742d881f30996110c2dc817e831b1f8c528818d0aca1dec3d18a27050a2134484834d14ae07142d3896b125a1aac2e2835f0c9618744e1893c869b24244268a5111d615943bd87a30a8e103c1c78633141e0d3c1ce861d03e6132c1ed89c30f39063633487e314ae24dc1628489078e0294403892d138629442b2877b0f460a140c6890d069906364cf878b0f2e0634528873f117a14f447d88f1071e109443486aa831b1674355893d0b8a18741af81fb08de192c0c6887110d211f24cfca510aca1dec3d185f10b3a1aac49e85c50c2e18741af864b066e21c443484cb07b519a63f18489126e24b416283c7014a201c4e18a510aca1dec3d18285133e283c2a387910aca19a43a280b50b3a1f5449e861d0829267e486834d870e0d3249bc489058a1f8c52885650ef61e8c5138285138609b44d28a27091209b416289c30fc629442b2877b0f460a143c88a13133210744cf880b070e2434334859d0a8e24dc3a280b50c3a23724d2ca57038a10741af899f070e24344d38b1b12fe25f449c864b082a185c4d28336934f0a1448b86aa934b132c0bf499f8f46294414283a50b52167448b86aa9333071c369498f838e09ca4c4c84f14b6151c3c883370eb2134413b8977026603f41898185079d1f8e4c48a2b058a12245138417131e0fe4021898706760b741cc8a0f0a8e1e4414284ad0c1624341d883ad018602d42d285d712ee1f544b8831f0fc6)) (q (ReplayFast.packedGroup 6 0x18c627480030525189e1e38346815b296c1fe804d015918564a58e648c1f296c474872e8c070cec24484068bfb1a040fb45f58046164c52945739caa37ec2b6840911a1102e6f08dfb0ada0ea42c0840b0ae517c622e88e71c1517ae24482c50b85177652f8903088117661da83f9071917360a48147095d171652985b109bd170e19d82508a071484133447f94b611fc28145bf8672099c029c05314b516e60ae86668b5f039c07289068b53054c3218a568a57159429588f70bbe052e26c877b0b5504de0a581370ba509f613e8c93017a1a7c6368c6b15563252234ca57142611a2150ca51009e0a82106c20d14a50dce36886d483b3076452a4115822a294a161c2c306e5058e0b18a528b4f030c3ae447d819611f2188c31114a9166648d82ca8b270ad441a443b87fa24ea1d3c3a712210fae1f58a5e87af0f5c52f4439909e1f021a1ca5f087210ea05bc343016d0b1e163863089eb1d3c4a6427b878209ea267c8530cad125642984f48527133c700409589120aec3da401d80420074194408194a2294c04a808103d900be054802f0525019e02a806703c905e60bc8a5286bf0d7c24a453780f21722291c22309d10c5e4fd89ff14d50c5618a8a87062d04d64e181348a370b2441a871689ff297c442830889e70fec34c441194a6271426c841089df098c0f987bd0eb216ba276c6ff0dfa099a263c0e7098d0e2e1c9838b035513ae1428354899f380c37a861489971bd42b083a90b02383439686b91cd639e4238800905720c9473b8e671cb211747048df51bc220ac2f74487890e0ec41c343cb97ca29445fc83cb0d06324c64a80ed07060442263c41503f614f42ec44bf82ba294a25eca530ef61c9c26f44b385020d52240c2c50901129e02d837a8903105c3ab423b890208ea241c5fb03f511fe56e843c836b07dc2c581b504e9115622a836b0d4911f63fc82630b8511b6228833b06a911ae4978a5883b3009c0cf805b03b1114e109844f954e06621bbc7770a0e0ddc26a85290b39112e1ca87dc88630524145435d93862704529804d14b50126039804906b902de04180b6883b256452c417f865605fc20dc08b03c9103e52b86390dbe10d2205ce791cd61ae439684099176383a203c42913ee11121fcc8c5119a29aa165c7c30d51066e165853103360fd625a8dd886e70dcc27d43db8d160ca21ecce0b08b901de045807703c901be037807681e3020c07843cf833a05240138a570f2219e21cfca5502ba105c188439d84820544034812d007d0e3635a835680ef01dc35a838c84cb153452a8c81191209921cdccc30d2e337c322438d80ee01bc1ab4383836229521bac90d12120e0a1b9c10f0a9a32244498cc505d212cc15341a7834e294a1a6c4d9139a1a4a1a5ce5511ad09461ca8250866723dc44d433192a2399201eca5111ee00f2196c39f0ce50ca66498c9514aa196436143118352016c01342a7821e1534644889308ea0f2c23f8cbb08da0a9c40284a685c724341d985f085c31cd4088429d94b62734397425989b2114a11ac3a5101508c619b88c2845b1b7c52b848308be2462115c31101560c32109c27f0469083608681348413270c48b818c83bb118c2b041db8c2e247449c417f86360c840bf418f8b4a063a0ecc13b03ed075e2e4837e837f1dd431084ec831b18744bf847683130c8c490417f846208b20b1c60314b503d6448881b10ae03d421387e68287061425e413d92361e3a08ecc0f0bea3032011c023144e297a08cc11914b5008e515802281bb296c47b871914b5031e5078688810f1f643ab4023944e021c08e83c7018e0d243a8843708620d1c4968a510ef615943d189c303fe075c0308143058a06341f08a1f1446008c0bf82590e4e0dcc27c40c7810e24b41de811d078e0f141628959031a201c06e818914a21dec2b287a3077a24b44ac89b307c2287c4d589a3144611ac06385df025206fa063c17f018e132c2c98523069605340f940dd828629443bd85650f46256452b8a0f0c66058c09e859d01b9008e03082c5082e177c094813508ee2c3430e802308de2434191831083af283c23e87c50fae110c32641bf826a11dc2e2861d06be06ba0c4c16314a21dec2b287a3143e26ac4d18a23029a0624434834a835f0d3c3bf81fa81bb294420786330f2215944d989ab08d6237c3d981f301ba18b4265875482c729443bd85650f460cdc265817f0bbe16740b186ab10da219c1ed416390e221a41ed414394a21dec2b287a314b627343e688f709b21e94221873f083213ac3aa813f026a178c2f2818b107627ec0eb887114d607640c3411d810e0f1c1e289590b92050c08e808682c3280c3be4143858a010c1ad411f920a109208eca5b0f9a27341e283c70b9224b41628959082e197c4d983f1143e288c2358143069210dc218834703fe01842cc84f904b20f3c25f88f911de133c3ef890d0e8e008c08e811f0212143c2e987650ebe1d842a185b103e609cc30b898282870ef44d9846b144626ac50f865f125a296c4e687cd08860f141e385c9058a256410684ad0c1624341cf85fd0552140c1a78143066e189c30b814d0c6614f447181d514ae17141af80b512a613cc3b3876b0bae17a40df4087810e25640b081c506110586528877b0aca197c52b8791131e0c220abca570df61aba09ec391027a) (q (ReplayFast.packedGroup 6 0x207464088fc84cb32044028a5f05ba2fe44118c8914aa0994449881d0c9e15e2132ca550f1233ec4028a5f05ba2fe441186830aa21ebc21f84b106b6201452f82dd19f62fe4411881f0f221b7c52a877505a231ac13286d286b7294c636835a8af331ac47e435b8c9e23f443142d199f6201452f82dd17f2208c40f87910dbe2564159846b1b0e0b1c36985a70af215d4168835b041608c23c4c80514be0b745fc88230d4632046448893103a23f4635864f14a9153e2a7878885a30e64046829f05a211b240fc6830d46154434b882686bb1fe41ae4431923a10c20bdc9c102f5017e411805e8fff36fc40f47c19b7e22a22afcdbf0abd1b8e6de88a88ab71b8c2ad47b18dc636a2211c4230ab51b1667887b089f733c427d427d84fa331a35bc27d1991002e13e800a817b02f466346a3817a3322341c0bd0015126e341849a893b1a0c24e44998d063312087c10f09311536087854c81f303e424c437786ee2942078c01501e10dc61b88a5e8d1f24343e046818d6e29522eac9c10d8916663478a508a831a8c52d453987661a02279c24309e511f65138a5e8137031404d43cd879a296a081c06504fe040c2ea43b98772297a0e0c5410de214e20a2c1c1028910e63f9843881a7034c23e413d909e04f21e5c7f110b61662132cc8104fa2fe42b280f9079609943ff43cb97ca043c1e54805944e29623c4c5510f110ba648382e88fff20143ff8827887e1eba3c4c7890f5d154e52b8cd102a6154a411c0f90a9920166648cc5096116e61de85b888d733ec16b882300161ffc4028551198e32ec52c879108d62f940878264904709f4640481b94ae33440a98718900b334452b800b02a6154a3ffc00b199215421c0c27907011ff652c87f78f2211aa2fbc27d1976002c6638550843b117c10e44bf804612fa02cc059005607b219ecc0f0bee30320c9ca5314b6294409c8411032607ea04dc33d01350666144824914aa0664553869888a7295413f814908a51f96159889e8fc712cc0f6412b811a11440e4812a8fbb1cd431845018a02296a394c71b0c32253c49f45898eb216220efc1df08490f2642783c8877f0a143e6820e80af280c02b4127824e0efa078ca510b9203c209cca5109b204e22cfca570dbe1e442cf43378f22295a199c3370665136e4328a5e8757208c6cd84da849b0eac12687288fb71bfc4424491922e1242285c9790a151f062a388aa8f3b27dc2ee44bb8f8607ca1b3ce551cb2256425d436186ce0d840d5423b88ae090c1c9823a87e70aec24483f2877702341dd474b8e96087c52b479b94a6270c13a444f889e0a2a3c9c3c7078a138a3c7ca5f08c225640e283ea8c9b366c2ad855d1062108a096c12d0c991bfe1d184b289030e6415987de88670ecc37f40ab89020b141d98063015610ca3c4c39b087d0f364e087c307991d96196860a8773110456883b88d6f057435b4371839e0dc206ec4510fdd00f652d8a5109b21dec06e803d0f7904ee09d8a548a47148c14942a7854e38023a4c39503ad156e2ad8d9b1b4d170e31f85c28e8f1d945fc80f90e921d1c443477f899e08c23aec3b301761d723b2c2710e8e221c0878be30eca2954529864901760ecc1638885002a122c3ae4475821e11d23bec33b0e7d044e0a381128ecb003c00b88848ebb18fc16388328d77108c2ae8da708c61aea3abc7c912fa1ad23aaccbb038a330c67d8a57199e336427d884919dd188e16487f50c451d4609483768e9f3224449474d99f610fa3a3c1c519f61ff239fc63f0895015e48d805686fb0df448682ec8e5f25bc58f896c8327296c26c81928e4729643c886d282c7296c3fa8a5314b627140b141a38356068a38cccdd19e51c5e4c6899314d509664e2825885df2704177416394a2296c47684d90fee058c391470383d2164a342c2c50d09072e36b81ca879711d41e545ab8a5e16aa359ca11114902a66408a5514a631b405445e9882a1a3a255c59d1265077e0ef85e9111105ee3c0817b095601e405281ec827704ec0d281a086bb13242fc42ef86ba1e041778a5a8d571acc35589410f0205e2347c7770d1d0d967008e0306ca1ffc1fc46ff85361e22089c11314a91a263448a528dfb289c52f415f94ae1e442a3815e8ddf18b44bf891712dd044e20f828a81d7044c07542ef85de1b121a1ca5f08c20d0a2cdc4570e510cd63778a5e8603296c1598391066a0a042cd8743060221120a2c14102891b8626686348d9f06b43678a528bfb38041b28e02849f0cac20f824f0bf90a661958299062518d631a8a5a8d0b0b2415986848dab09244b846d1864e0a8a339c31b0ce51b163c0835d05e112ce046845109651b0e2f289050bad0d2e25c8dbd1c2a3aac3d0834a8d6b250457b893c869737b41a546a98c421a4a338c6710dc110c638d84308cdb177c2f0866d13fa17e2352ca6b13fa173a34cc2490e990a9e1fc8e028153193c153402d815200b40f6468f8a52099a253ca550352129a344c4d909bd06be07380e301d2283c0d746858e76296a340c90d0a8e1d1232cc2851281089e11386588ce70a0c17b46679bc20744448429d89a20a7232cc4b70d22295c001822503ed195e48b86d88a0b14b42824439925210e20d0ca55033e2a1c0d0464d838a00fa0e5c0ed03960ca2324ca2b14b119161c0890d05d9190e0e386e906e1) (ReplayFast.packedGroup 6 0xde52d82b314561ed45fc8823005622fc1718ded0eee1b4c3748eab0dca33ec25c8d9b19a2295c1c88e151b0e05543278e55122e16746408c8911261a8c34b881f087e15743e3892505ea0d2c2b08d8f0752232c3968e0d1bf223d46ec8a03026a00da0aaca5b05660cec1c8877714a6197c48b86a10e3e16744e1862100a607cc23b86b5127e0a143df842905ee01cc0aa4191922e1ddc36986e5038e294c31089c3032224fc4d587d7109e215a168c8fd05a1130e142863c89771ddc529865f0e4104d648b813485eb296c29184e905ea0c8430f87810dba2112253ca1110ad11b6431835a86ef1ee4369432799b2229a015c76700550c0e16282ae854722443e0414b8f9a25ca015c06504fe1e4452b8ded0056366c51389591456288c50f8b010ed21e2c2db8cfb0b96208c6408c8910561b2421f881f0c9a23e447d864f19a238547558a5f06760ddc1ca82c70fda035405f83030296105c26288c703d2111433a863f090e0c9a0a5ce811382245c72a8dd908c6052c4e0891711e6109435a82850c79052e23689c1122e1ddc468814b020e14a4151446d98da23f44318cd9114e228c3ff8df90ada0ea4465872d1c1a380470182a7119e274c4bc84090e761ad46d188130cf90dde0158a271446287c3b4878b0b6e270448b877704ce14bc0498a5f00b20e9447984250d6a0a142364327875a1eaa181c9c1087212543e68a0311ce03bc2d042a38b3a17e40d8c6b5085213aa089c5c90fd9016648b89c10eae1ddc36885070b32140c1bb80ef03f61ad428684ba805700ac5138a5e805725643c8802a80af15940d8403798da23f4454402b9b36320400585cb1046322441586b70aa2361c364855914b612e42ae86f319a2295c70a80371d0237b413f806519f610fc3e38925144e287c755802b0c9e23ec7328e550246015c48b8a5b0aca39543c58797117e243425c8e151bda01944e1862100b2245c7008e03054e233446289d312f216f43d982850606114a02cc5610752232c3968e0d1bf223d46ec8a0304121be436c81c51216235c437864a80af31b447e886319b2229c32986e31bf2102c2b684b511a500ae5138eab1602287c52d84b91b36320400585cb1046322441586b70aa2361c36485590aba1bcc159829f19f610fc3e389250b8e1e2c3cb88bf121a0cec70a80371d0237b43bb8a530e421c7c4e18621054609d419388031caa10c42b083a900561e3c52b402b9196245c0158e551bda366c640800b0b96208c644882b0d6e154436485590aba33ec21f87c7124a15841d48eab14ae09fc032800100ae376448c88f51bf2383439688cb0226051c230805880571cb43a0802b1c1a26e43cf8df912ba258425388f4805739546f68d9b1902002c2e58823191220ac35b85510d9215642ae8cfb087e1f1c492856107523aac52b827f00ca07cc29282071bb2246447a8df91c1a1cb4465811300561632253c0b51bb101661e180588863242427443e98e5e05240cc43378282066211ac8a30ffd084e0768196836b363c43241b1846a142201bc489144e00dc1f88847066d00de3c88a5b14560aec0d883fd0b72048c732864f1b0e320400585cb1046322441586b70aa233ec16b8a271d5638544d189af135626cc3b48b01143e288c6f6827f0eee019452b8cd10d92130c21f8d9b084612e41f484170b26129c3e381ad042613142188e55078a24943d9803712fa25fc09481970f1610940da813d11e2149407785aa836b37641c8833b0a821d2447a81f717c637e410a848f03f6218c0808cd90d52229c63684ca8363296c15d89a3135e26ac5808a2704fe1ddc0328a530e421a840df862100a60fa420b861b0362084c1c886730f2206d452b8215108e07ec3ea8850908f0cec22884448997211c26548a990c622a248cca5708a21112488c8631181064652985b10321242636682a68673041419c45cb8b962fe22dfc04d0b7d240e24a823091f7051c20f844e91f3294c31083b691df289c52f48658f622192475c28508d9239e47b85aa8817376420548d7820a04042d548d18c420d32368c105124d0ce6080833889cb1b44272471b923a1c6a2d6c91d0b59231e0ae83e8816302c452f4851877a2142185cded096a37d47068e09061520f652b8cd102a620f2461c4e91c19102670684090dea199a3ffc8f50cfe1ffa45ec15312cd22a666c88a782a60aaa450ccbb10751e863d088e48c7b023431e45038eee140a038c1a900b601c22d5c7770b55227e52f888507ad226e0e383d686ff030c1bf45e98bd22942443cd91094910f6080843c90e30aec1cc848903ad19ce3398a5a8dd71e44375486d80460b1c5294869905e233c0e8479d88521e721f9c3fd07e51e363c684b914b5219e40e855e86c706ac1c5836306b11a1e05f8686883723f4420421b8436106a432c7ff103b366c6d1430f86262b1418744dd876a08e2219c5150426086200ac017002a18fc219405389ba014a087c10f103a320423a444f889e295242bc42913ee1102427ca1108c225d2424c45b08be0c72416c1fb0b3a20b241dc8c1055613ec41ac1530af120ce5fc8569091d20ae449865501f1209e4508a50900b210432a849c853b0a7452d41bf837e294a3c4c43f0c991b2635186968af3333c420435b94ae33440a98cd912ad0b4643186c884cb28ac13240f981f2))))) (q (q (q (ReplayFast.packedGroup 6 0xcec52887ed018602ec67d812502d231b432f87751bda270448b87571caa2fe470a864f1bb2366c74081231cca2f942a6806519023224449817304920bf443d84791b5e1b9c36987230b6e3344364881f181e10fc2ae848f044e118c1498cd902aa03942218859081105ce64087570d22395452883950676048c18880270a4606940ba81730f5206e416884430852215c142845f0d6201cc14141b997ca15343278c8911261a8c6ec868314a207ec483891f042a123c113828f03ee3614159832b03710a0e1b081f683730a0c17d41699382245c3ab8bf91c2a193c6ec8e8117ca06e42a68683021e1a8c2a88ded1caa193c6cd82490672320418884750a46218c258843f05ca193423185610752232c3968e0d1bf205a427e8293046906e643d8c810a9a1a0c08786a30aa237b43ab8e551bb2366c0918e6508ea218c258843f05ca1934231816901ca187c4bf893d0f66204c3168d8506b505a62a6810f0d4611d443184b1087e0ba40aa4125922e27040b4405994a201640dc8a5100b20b2c1be81248373040408487cd14060c7c43681b9078a0f1c31385c910e21d9428041b98bea27043b981b9087218641a0431f8f9a23a418f41258046294c162886d097e105c3f6833b072a0afc05f848703d20c0c092437d80b223a43e68a03109a181441c431f821204044e087f5106d0b2e02c84bf082e295c36f87cd140629440328a0f063e20e40848101059621b416283d1125a0f141e386270f7617241be89530d5d0f463e685f5138206e43388439068303f429242cb8f9a280c474834107a224b416589c107a7168407e883687a3008c52985f50a362704307435b8526102218fca570dbe14fc39e8432855f0804102844e82d3295c2cf86df0f22103202cc05914ae294419d82c5072a28ac3f682bf090e02fc06081e90c060b1420b891702d20574157812580ca009c1fd816f0f5606ac092845b09510166528833b04221e4436f82c5082e0e540328547141e28ac3f682bf095a121c06180bf0182243421681e90b4a270448b87230eea294c3ab88a5004e0d6c02c43138ede1e1c39c851084a31dd432f86a88373042421e4169872a294c4e6862112720234475411994061f340b488e9109a046430281b88443289c1eb4211858a09420ebc15d07e5051e15981d680d7294c63580ed083501663d5844680931594024802b14ae1b7c3bb86d2809301243b5833b0006012437481c70bba10a432183c30782116437386e5005628ac03587bd0e76275c089805880d7000c23086e90676071c2ee8449089a190c1e986df07a2051c0328a5b05661d0c15f831307620c6c18f8321063a095c108806b044207da024c56500561ddc369400380060124265856b0ade270421c814a8997012400188f711ae00ac3bb84390da61ee407788e70bbe20e2262c7c91285130e0328149033910362e787570d66215a1f6c3ed1616103225dc8ed0ec90f3e6c28408809325640244337866e18fa1c5c3ab1bc1093605b873e845b32244154049809215ac373802b0eee1b4a08bca57141e045a024c7ef049a0b1420b856509761b7c52b81c7067628ac001802b00ca23e44e0891702ba1d5c511822d078a0f1c0898059098610a43808a0113fa215c2f285e3082a177c2d988890cda284422f845b121e088c1e789d3050a0e2c4ba804912e111fe2318154845b000c47c815d06760b1415f84170dbe295c37481c700ca0b4c11687ab004d09362b284c50006270425d86e50f7a33ec39d89d70492245c3ab88f91d021ba475586df14ae071c19d8e551b36048c5158ded1cca00ac032824d00061c24168424d882a130c3f680bf0996042427387b900021f0c0ad847f004e22fc1d883ad0f56093401b44cb8fda02ec5fc8c811046322441580bf14ae0cec70a8dd903f613a417188bf095a36140178191004e069448f44c589761ba40e3830889871ddc133870500b1055672a8ded0d2213a4155856111461ffc46a4059922e27043ab82d1082a1ddc2f4805909da099c2e788ff11e61d6c37b810702a912ee01585650eee1b4a236c0e70bd110266cd8dd91b1e06d46d18df9081215b443a42cb8fe2216c165440d82121cc21f6c10910850d6e10082050d010ce603281ad004d0b4607080e50b9d0a4e66888a914ad089e24c865510c5089641186c908da193c635849906b50646364881f087e1aea001c77700061b9c2b5802b0da5000e0c88959000506465138a5e82ab144421240038676296c1c88a2b0006030c3054003800600ac40040038aca000c5138a5e806f1eac0d5845b0881000e4ac87770056296c51586d30dca0acc032829f00063a0401b84e7097607cc2c98001078e17243838338806f296c1598a570eee1b4c3748417117e0b8c1d8833b057e071c1c8859d0322057401387ab07da116c27981aa8007296c1598a2b0f6a2fe441185690eee00ac36986e91d561b9467d84b91b360cec66883911c2a361c01b80e30006041408384e7190232540f9840d1912224c3518697103e10fc2ae87c70976055429784b514061f142df834b0db219cc6c78c6d044e0b420aac1231caa296c25c8d9b10463224449881f0aba361c3518697087e1f1c4928ded19a2295c7328dd911ea37e4205856d0ca60ea4465872d1c1a0a4c11282ab19b2218c47e848f0e1231b45f184c30db1) (ReplayFast.packedGroup 6 0x17b4079804f09e2171408d885b0b3a04dc233429b84ee048c5fc882312f225ec098878b0aee0a6a141c28303f50b2e33185d28587289c02c8a5f0676114422242a18af60dfa14dc2a7032108460a3833b0421016652b8a2b091a01620aac86d058a17d41e2895a80b3051c1ca8791058a0cec317838701861fdc0aa82788093012402c428f833a0dec0a4827f0cf10a0e52984d70c0d06c60d8893e84f70e8c19787e284a315ec13b422792b228ac45f416394a215c432f81628443197435e400b8016154a10ac3fb074d075e21286b4824b15346448125091e089c19341bd940613042ce84f6837706b40b941b980c207a208bc57d065503b607686d7022d06ce08e8c0f181a16bc19e85f30d490696528856501ca11b20cac81d0f81060e3ac872280e30cac03881f682f7103c0de85da82eb1fec2d1402199ce1d2c672401f8042007c04b40e981ce03a43c640198032006c04b415580b2051e5138a5e828b0d842ab41258a2e043a08bc795065104266c288e5094a1f02080c1c9065e1f6a044c1ab0f56162c044836b06b1016602c81c50201041e7328e551bb219340da84631bf215b41d488cb08121cb407288c2820b245c20f858d04f60a6c1ee8407050a26043dd41019456295c3c88059038e29443f680c30a8e1c3a077c403074d02063968eab0c51016602c80ef14a2016452d808114560b745fc8e1504ca361c5f2864f1b3612e416382b30aba37b425a8a27020a295c6688cfb0212038407181070202241c0aa8c8118da09c423a82c3094208946c78653094a225c3e388670f82236446d8de30ac23834704830b0e5a117417581251d02045c2fa41259d560d9a084ca511456041467d808100b2296c51384b504ca366c25c855d0c9e0b745fc8a031b0e2f942a68109024a0f0c1e381751d0220ac364843f0f8e22fc1a5890d1b1e0a4c0bd8c6d041204d432b834f0a7a21bc1c7412582122944515810514ae33ec040805914b60acc51384b504ca366c25c855d058e193c48b82dd17f20e645018d8717ca1534092814702ea0f14052882b1d02175442286c909820c6c21f888f0f8e0d2c6c78293091e3202077ca530eea18844e1865f021a03ba08bc987041d0426515810514ae01640a28a5114b60b1c0a38300820b2944515805914b60acc5118399010219c45078117020a042408384e70626065208bca51145601640408a5b0566045c51382c7009a0e640d281b302b201e419d860b070e05a41d883ad048a1dd40bc8183080600da0d9ca0f0a8e1e4433886df122e0e645018347028e0e1c00083c5014a243429285d505da03f4260887b0c1a258439b41a594a201640408a2b022e051402c8a5b14a228ac16381470601045e50785470f2219c436f8a2314b60acc02689170732167c21a8739022e042408384e7032b05cc29287d7079219141da877902d1045e08b8a0314b6229423787cb080a1eb2092c399068e049419a414787320d1c0a3417393a626ec28540ef94a6197c077876281032f942a680810202041c0aa8c6d021e1a8c64a819510c612c45298a2b1c2a041460780df01c21e346ec8a5100b2296c1328d871b360b7445f87ed058e15745fc890d018633ec05f870308c610fc7408c810f8e0b0c47a86531bc21bac52b81730ae6289c755419597ca11d4640415593860942088c01d0221020602c808114a61dd4310815482f723f4640415594a6270c32f84df01df03bc27282a081032944515815500b2296c0b98e15122e294452d804d0c9e048c1d18d9b09720b743f682b3058e2fe406180bf1bda19cc3818e810102245c274897f05e902060ba8893144e39546ec8e6519f6361c5f2854d1d5606447558e5519f60cec5288a5b009a0e8c6ec8d8717ca153434184b70dbe1c8c122877518da043c351828f093212cc31e87150e2613fc447808102b60b540bd81b282eb2f942a68c89190105ce19d83a3024a289c1a141558b3e167452b87910dbe28ac48b8a5100b2296c0268a0f0a8e229421a87d5117e1fb448681691156091438681950d5504961e083c3028d03ee20983bd03ad016609289c108720164273849502950166092805908721f345018917138220e442a88e30eae0b4448a86191206032c07d80ef08f2275c4a28947143e25ec29687cd1406198c29e86110ea6125c21283d3037602d2092c22100b2049451580df01c21e3452887ed19f62f942a68107138204041288c6d021e1a8c0828c0f01762fe415b8227096210fc6cd8c9519020b0c45186830aa20b9432689250186399472a8dd901be03843c68d9b17f20b0c45188f51c2a3a040918155144e3aac6f68dd901be03843c68d9b17f20b0c45188f51c2a102c20485ef1b0a128445f8cd1121a1baa0aac2c30246295c6678a2709463aac2f7840a824b088402c891713823a040918be514a204945298c6b0eea28ac32f810f1c2a1fb43b18c81017633ec23a882917f23aac0b48dd90a9a207c364843f0c9a118c66887571caa366c7328ded02aa03940768443052620941e74155920e05541138cd882d31b7c2d34125944e2944515822100b21fb405f8eab17ca3a046ec864f1c2a33ec05d8bf91382245c3ab8169024a056c528839506760c24052863c82d3366c2a686710a1a320466889071912123c4498863044a207c66c864d08fd049602c82211456)) (q (ReplayFast.packedGroup 6 0x25e44bd890d016a1fb431180c3026214f43c585b5105a10941468228801700d40a3833b072a376402c82c702060b240568cfb17ca245c7408307143e289c5118a2b1342012403687df095a3aac70a80c31bda243472a80c914b636140828d9b1cca045c01a8147015a0cec02c82c7060e289c081839500da032452d81051cca366c6c28049059228ac3ef80c3095a243413b8cd11caa2fe46f68e151d5626845118a1f19f62f9448b81230c9e3a04310814f1902017c247800b024a224c11282d71b1e156c08387c710ce04da08bcc6d021e0a6c35a82850c79032601a814706760c1c0568059058e289c081839500da395402482c914561f7c06184ad121a09dc1d88bf91bda385475582bf1342288c50f8dd919f62f942a689170246193c7408265009a12e4077814500fa39946cd855d08c6032413284b90aba118c72a8035028e012413b8bf90206016467d8be5122e048c3278e8110261ad44bc813102aa1e2c02f8c81054e224c24782250526047a064cd870ce605646c384b9009a39546ec854d0246193c310814f00be224c0c88e011c061bd400388cd06da23140f5822f12f216f412b8a6903620a1411f80c9022e21120accc6d021e1a8c34b8191087e380470187c7119223d4447840b056e0a4c3294117822e09aa0a7cc0f181a16bc06488890361047e11a8876820728ac08141198186283c0b482770ede24141da842514d618e42aa4103806a051c18380491446287c5808059058e040c5138eab096a280c07980ad19f62f9448b81230c9e3a041ca833b02321fb45fc80bf0186047c52d8265009a0acc25c80ef117e0514339890d1cca09dc6cd855d029e366c52d84b91b0e395470a854d133632042608c89111e224c24782250526228c3298d8f124a0654470414f90f610ec24882ef05e60a041a981cf02b611040d38848823f125409e8a03122e27043e687bb05a2052c4bd84c906ba0d3c29e86630a0a174c3a9811e820728ac01a80f30206361401a814700b202b467d8be50a9a1a0c3278c811912224c351855105ae296c4e0811917f238541638a230676376448b81231d020c1c50f8a2700921fb47558e550366123c43184b1087e108c231814f1446296c4e089170186051c19d83950f2209dc2ff890503be1ad4142863c829f0a4c6f68105029d05564e08917181e30342d781b30be628042fc4105817e14640828370829f3994083813781be1022082c4610209040e09b80c309720acc02c804d006a051c05681191c2a0b1c51183951bb203cc67d8be50a9a048c3278e81060e287c5138227009203bc755890d076209dc6f68e55028a39940a78035028e02b402c82c7026e0c1c51381451cca089c48681190186012413b833b017e39546f6839507620acc15f80ef00fa3aac50f84b904ca2fe470a8a231bb203cc67d8be5122e048c3278e8113821cec0d98d9b0492320402f848f0aba224c112829308c608d46fc810302b209ea081c311004e21e47008e030dea148c1b488cd03b20a5c081414f9b0e366c00381910113224c6448c80800f380470182a706da001c1b2831d0111051619d82b10a320dc209bc059029d046612a833b049a112c0ac81410d321a12078c3990ce2051c2458791009219141c087d70eb102b65158a570dbe151c3c880ad01861c3a056c059028e0cec05682c90896295c36f85470f2210d4507815f0b3e0e541c2890d01e2053c52d40f18ce21b7c48b89c10fe6060c2c4870d0e16167426281fa815b051c245803501e6295c2a387911446051c02480f1028e012452b833b072a1fb41ba80ad04a103ce48b89bb13a621ea078ca570176030c0b4877902f502b605d814714561fb2044c40105e5020e231856280fb02243d5814480b328ac0a3848b00b2051c0248a03122e294c4e1865f037e1dd4310810d028e287c511807d14b60b740c6820d08ee0d3c29e81d312f6198c28285d302ee047a03ec16114a501660a3848b006a051c19d83950c1633ec635869f01762fe407c86a314a61dd40b48697087e20a472a881f1d56288c6688dd91c2a048c32f89c3037e18840868e81143e010c02c8a530eea05a43c78a5680b3399402c8a53006a270c3ba86210cbe04340df8a23008639547558c6b01f2376448b81231d0223e43ab8be51b361934348846300fa1d5c48386cd036501f624c8cd9055608d443c8ded1bf1016652d8d87097237b46cd8190809f0cb41cc829c808713a43658430806b00d42448146806b051c1618043125a008c52983bf1406013c4e089390c3212541e283c70b9200d45158154806b1fb401a8118809f010c161802314a621b41628a5b041e051c51589868087051c20b82c5072a0b0c496821100b201241e283c70676044c2e4837507120a8451483ad0762010c0ae82c7042a07a40e7803700fa0a1c2a485d30ba209fc0d081d904060014056885713820b4420a85ed01e1010e1088395058a0cec16183c5078e17241ba81130092105c496805914a61dd4310804314420f2c4e682950106059403084f9009e13c42e280270d9e217c28e82828107289452986210eea0f1449681e9039e081c04182870b6206c42a4816b12f225ec165404384220b0c1e283c70b920e5419d83750092044c52986210eea24b402c8a5b008607a40e7820701060a1c2a485d3138606c44be897f082a) (q (ReplayFast.packedGroup 6 0x6ec0bb41bf94ae10e40df877e83a30a640fb416394a2294c3bd8162839f005419d82c5100d072e65d8c6b021e330c5298049056e0aac3458cbb10760aac2d480ec837f1bec44e419b91221e8400f80e903961a720accd8514b6366c65d85311c02380c37a8369119e0ca40e881590335025e5fc8d9b1246025a0ddcd9b09f6194407a41b3820e330a0d8ccbb118205aa067c0bd019d06b6032822a834f0a14049888b06ad06461d984e308c9060e0e381c50d5d025e65d8be314a220bc04b80e904461cd41484097997620bc00f8019012e109c0c1418d91ea1ffc00f8019084e0aaa0c1c6ed054906065f1883314a105d66ec817482f7249443384b90cf905e62998710827b399409e4177832a02020bac8f5010105ae4ab88350d8900ce01984dc808713a4021861d0f3505a60918e7882cb048c07b416185760a7a0acc0210fb901c62a3807082ab296c4e2886b10de0aa206acde10e5a37d406a41198fd63a0408c414f852e07ea09bc137021d0536740849e8297212417b411f9c021bd408f4145864a04c60568130827b1fac091813c822f032434d81168283361452d88e51bc237d4077872d0632160406480090112127c73c88990d360f6470186f510d2147a09ec5810231045e44c8116826f19543a7413181120022083c0f90caa041a08fc1b51b1e03646d183a90b0203240048089093e39e43f5872d0c6e03547018df5119e199a040c5610c6e0ea404041198192045e73c8009093e0222078ce5901e10416175858282070bac73640f78d72160a078c6b91cd903be6fd8e0e81b337e42b340d59bf2383a067c6830aa10326755854a815b3aac23840899d560ae203ec477036101c6013828e80db004c343405f944e296202cc3ed14b5012601b849a80770fec11d4037821e126201ac25914a5002e7008e0309d2233401d4007945600d40a3807114b60acc183804913522684580805900da002c16e87f7000e12e4163804d04ca33ec70a8a271406245c3278e810676089c15f87ed01de24341d880bf01b605146cd855d00be00043e281cf02b61b6401b817480bf37b424a8a03122e017c3dc85250b421ca43cf814d10fa21bc4a988b280bf366c48b8e5517f2208c6c38a271d5612d407b805f18da03e43518697087e1f1c49285610752232c3968e0d1bf21b8c329829311fa320202fca03098214bc3bb8621031a1be440c4049806a051c0388a5b060e37b402482651b0e01640368cfb05ba2fe4411864f000e017c351800b0fee1a5c21f842309720b1c02683991c2a289c75584b51d021fb40a28e5501b6366c3e389250ac20ea4465872d1c1a37e43718653052601f43c089c305de05e43a382810a6e25aa03ec495027a098c2b28bf9122e21ec64088fd18da188411084770f7214944a4879e80e3051c003800b138210e424a83070092034c0a5406d800e002c52b8671099e01b400580070eee295c36f85a7056603c2036ca5b13821ef4370877e800f01641638035028e0cec1ca8dd900161ddc48b864f1d020c1c50f8a27144628ac024860b1d56385467d80bb018603540b48a571caa01b416489a1095a37b44868089015a01643278035072a051c19d8a1f14460c1c0248a2b0c1602ec00580d5058e289c3bb816914ae01b44d082c9095a24340448535076237b415f8e5517f2208c06d80d9019e33ec70a8eab1bb2048c74084b901de05140038777122e1fe43f98757102e203440a88130d6a25e44bf82bd1032176429084290b41001e03e8e651b36361c0c886731c02380c37a800706da01c41178a6904ae244a056ca5b1b0a04143ab8d9b1cca0a6c35a81b11022203c30c861f0f7a148440c408997f2208c4498c89190101b601a814706760c1c1ca8a2b0c1602fc02c82c7144e002c3bb816914ae395405d8bf9104603540618cfb1c2a3aac0248a23143e2c046ec81230c9e3a04079805f0d46207c34b843f0112051c515830719f60cec1ca860b01762fe4411805f0d461ddc0b48697087e207c0798a2714ae395406a80c31c2a3aac5118a1f1bb2048c74084b9044e05144868ded1cca14d46cd864d054e0644231806d1b0d022652d8d850e76041433684231b36092473285ff08c609fc3c582a7015a208c3518697087e1f1c6ec881f0846118c6408a570c9e0b0431f815b0282068422781ad05fe23446d78c6d11ea23f4044840a815b12b46f6890d00d9022614988b880db21dc29a80f317f2208c5118a1f1602376448b89c10e7619b464085ff0ba632243b385430a7a224c3518697087e08d414988fd18da18840d8897b1292167421285850e3620fc3e184ee80bf208c044400b806a002c51384b500b20b1c0818147015a33ec5f2864f1d020c1c5808a1f144628ac4d0804900da032408b89a11406245c2608e55060e28ac52d848117f212e402682650732361c1648ded1c2a3aac2a681450ce6223c02f88930d461a5c21f84231b361f1c49285610752232c3968e0d1bf21b8c3298293091e320208bc3071456051c3f6410780be224a064c307145601640a38103058e002c5808a1f14462684024806d14b612041cc82c9122e03c408c8791017e030c0b4897904f209143ba86b508ee0e1c142812f068a21140ad832303760602036c2c9028e280c48b84390f9a1fe43dc852504161864286871b068e250c4a78953095a) (ReplayFast.packedGroup 6 0x20f45158e151caa035202dc1f503de067a017cd8517c6153465d80cf017a00b440d85590016295c52a8cfb087e108c02c830919a2296412a809b190204dc6618cd9005e28ac02d402f8d0a18fc017808f0d31016e19d82bf1c2a37b41f5845102a6048c7328d85076604fc4058e8119f60e4c6cd82ab0f8e363c72a817b1b46047c0408dd9032a0d4444881e50db6087202cca2714b100f652d80590ff206fa016cd8514b2296c01e82c51b3632ec005802d01ce2f8c2a680bd096229440938a550c9e1a14640818103621f1c06785590846092474083eb08a21e442b281231cca28ac70a80f5055e07e46f6806500b60bfc0f280d30bfe36bc04285e1124a18fc291820b1caa1dfc0ba40f599f6049c01e8d8517c6153465d80cf017a002c01680e7096215645288a5914aa193c64081810362108c1628d9b0f8e22840bd8e65024637b47408a2b1c2a363c4608569199e074c0dd81951caa020202cca5b138203fa01ec1171c2a296452d80f51b363a040058a51024e00b452a864f07d6284419d8d8517c6153465d80cf017a039c25885590aca15a448b89c10246399464081810362108c3e38ded007a296452d87f90fe61bec6f68d8501ea366c65d800b005a039c5f1854d017a12c4528812714aa193c640818103621f1c06785590846045c70a8e810f2215942b48bf919f61b4c450877b1b1e05ec63688950cf6395406a403d90f6092401e8ded1b0a296407a8d9b1976002c01680e717c6153405e84b114a2049c52a864f190206040d887c7019e156421181171c2a3a041f5833b08a21e442b281231cca019413c838719f622840bd805903f207941a88dd9033101666c28be30a9a32ec06780bd001600b407384b10ab2294452c812714aa193c07a8c81030206c42118d9b0f8e045c3c8856500ca33ec02d85ff0bc2148c6f68e151d02048c7328ccf1caa05da01ec2af199e074c01e890d0dd633ec450817b02c6050201ecd851b362f8c2a68cbb017a12c40c081b10f8e033c2ac8423118238543c88a510aca048c7328a5b0fa20c3402c8cfb0fb222840dd86ef1b1e05ec0ca84e90c6e04246fa8de11bc6376401e8096828332ec4608d9b1b0a22840dd818d1b1e378406c8df501de04240a08e008333395408f41179456296207ac00b0076294452c8127005a295420b815d07d60cec52d89c114560afc07a89b3022e117c100845b040a068a08bc16314a200b452c85650f22049c005833b14aa28ac4d980f507d628446f68d9b1caa193c6c28be30a9a32ec06780bd01ce12c42ac8569122e333c66c8c810302074c0d884230f8e118c08b890d1356237a08bcd9b1c2a048c7328d8514b61f443e98cfb00b21f640c681bb0dde03646f084e9075222bc6fa85810e5a1a6c08b416381fe376201acd9b024639940c681bb0c6e00d207ac45106762954515854707d628443c88565122e019402d806104f217fc335873308ca178403381f909ea1454289857f0faa26ac255402d824e0c241f5833b14aa018c52d89c114b2002c52880f505921a1412482af005a12ec07f8be30a9a32ec0678d850016295467d82d7017a296409381630336320409b839b087e108c6ec84631bda366c6618e811c2a193c0918e65035231b423a88a11caa047a0bbccd919762284420817681ff18d426681be805b031407f802d011e06620a0c14109d200843f340f59b0a296452d812702c6066c6cd800b14aa33ec5f1854d197602f46408137073610fc3e380cf05ae108c6618e811c2a0fac19d84510c9e0ecc0918e6514a21f444058e551bda06a463684751142363c0bd811f1b4602046ec819506a203d40f2884103f2333a0d4ca510aca296c26c877b08320f3439185bb01a61bea0cdc3b3058a04fa0b1ca2b14b100d63968de10fd637d473c869b006a051201ecc6d0c6600f209fc3090f261192093ca2714b104860908a548103047c1fa8080823f361452d81b5023e0202090c1a900b6067202cc0e101c6016419f40e794a215a45fc8be31986041c52a40359cb2077a005c48b03d60f5c5288a590aca07ac52c812119f6049c0058a5114b629640b1833b03d60c2409084bb074a0314405802f005a1a140478249051203fc145400b94b636145288c6b17c60b645fc80e70a9a32ec05e810f073610fc52983b70c2e00f46ec81b51d02033c2ac842308c623cc47f81631c2a197c3bd80350822048c7328a23001637b472a8080824f294452d8a5902c60cec0f58309024233ec47988ff074a0fbc72a880b19022f8c2a68cbb017a31ac087839b087e36145298a5114b60edc30b803d1bb20b645fc80e7036a363c2b480cf0ab2108c23181631c2a197c3bd80350822048c7328a231bda002c2b0863707521cb42c087eb1cf205140ef8e590d3637d46f081b7033504860f58a5914a6294452d83b70c2e0fac508865f0ef600d420889cd09b2141c2848139023616740fd8193027e1f240c587f90f7a049c24981210cc9045e3f58e591cf2077c0a241098e5a158c18c8581022d03560918e650f42042406c8081075212d409e8dd901a907ae5138a5883bf3994091865a83b3159439141d397c62fe40c0880481db29442b2877b0f45039e5f181cb0dda32ec5f18c6b021e330c529883b03a6039c07641d399762f8c635810f1986294c52881cb042620ea0bbcd8f02f6)))) (q (q (ReplayFast.packedGroup 6 0x2174049805901ed046e5158a5881b339dc06c40939bda024a08cca2b14b1045e5158a5881ef0ea407b410b8b02046207bc58101ed041e52a8c81020d04265158a58820f193c34e410394b21e442b2877b0cbe226c13940ff8c6e03de04e872d00121fac069808880db0e84121859a801b003403640f58a9a04dc52a40ef94aa208c11640d99cf60c92056ce790159034e73c814c819336443d8409d9d02032204bc92501b1024e2af80d8810f24942b040858abe1582040c3ab0f81018e0e98a5480af201452a4043876622fa017c085038600ba01ec56514a1005665d8a5517c61534640813719862fe40c080148077010c529400b820e2952002c00b0076071452b8a510ffa001201dc14714b100d65f18a5117f215a424e402d99022954528856903a50056450864f0395001652c8a2b01a6122c52c800514b6005401683b301a60cec6c28a5517c615346408137001632ec05e839b0e9a366c3e381c9039a18fc0e28a57141e3a040678cfb05ae108c6678cc319b22ac452885650fa22c045138a1f144600d4327803b0766296c52887d10aca245c507800b038e13643bd80570da604e4283827f0f0e04a404e87d90faa021c18a82490f6618b438e81fb030a042c08d860102e6069c1a68a6b07f224d411c403b98da11d4420803b007a376201dcd850376366c70a8463031a00ec6f080590e5a0c6472a813c806b288c50f8b01122e296c4e08a5114a6104426c877b0a1e04e428381290236064c0fd89a9031625d2016cd8514aa2f8c2a68c81026e002c0698cbb017a0e6c3a68a59000a00546cd87c7038a295c50781231cca3a040678cfb05ae108c6678cc319b238540e38a5117f215a42b28723007a057c0e9877b1bb200b40dd8a5318da118c01d8de10c9e016404b872d00b60c6444c81051cf2127c513848b02610056069848b0016034c0e481cd0c7e295401a8015032100d652c800b01a629442b28d8514aa2f8c2a68c81026e32ec05e839b0e9a366c3e380051d02033c67d82d7084607146678cc319b2295c70a81c717f215a439181d30ef613ec0dd8a5318da363c0bd81950c9e025c6f18035144e296201ac035007a376201ac05900761cb418c805b0246041406480090112127c73c81031cb637b404040058016034c52c81c514a200f400580d30392122416680ef032229640e2800514aa37b45f1854d1976033c6c28cfb05ae320409b80bd07361d342118d9b0f8e295c507833b14a2159420b808707661ab41e280f50e8e05ec031880b0726294c0ae86ef06060fdc04985611caa333c6618cd918da11d432788410376363c6d187c10c6e0b7c0918e150e5a03dc6ec8a27006903d600582cd0912296c52883b30fa2071452b84d90ef6273409c8a5b0dde26cc0a140ef9b0a29545f1854d190204dc00580d3197602f41cd874d14b207140028d9b0f8e295c0678cfb05ae108c6678cc319b229442b481d309f606ec6c7817b032a03bc0e28a570aca071c3bd872281df294c636864f012e048c7328e551c2a378c02c872d0fd639e401d83a90b02034c244800b038a2964528803d1bb2016c72c81df144e0512002ca5b01a61224528800b038e29640e481c514ae295416680ef14a627042dc815d077a105c558833b039e159433787910a8e060c391815f1366173428a8245000a048411980f51bb218d42c385390bb60e1c261835102de078207ace151b0a29545f1854d190204dc00580d3197602f41cd874d14a229646cd87c719f607146678cc319b2071c0e48a5701de294c3278c6d08ea21040dd87471b1e368c3e08489039e025c6f180590e5a15a472a80cf05ae108c0bd803b07522fe402d8e59020605940b480f5144e296207ac1451bda02040bc40ef8ef6197c2b285c081a729645138a5e813b0fa4499400b8016297c5138a58800b1e442b28005082a0cfc29c81ac813712d431b409394aa380470185fd0c620db404e825304ba29a2040c51f02b100de01b8cd88017296424580f514b624b400580930c3e03bc1de897f14aa105c5288a590eee122c4e0893d0f860cec2b2800301ca03842088b010136143406987b903e6081c0f4808104e503d6513830881df294452c856514b6270452c8a23143e2944049892d14aa002c19d861f01ca03843bb848b12fe14342fc893d13fa1e743e1800301a607cc29087b701e6209a074c1a5090503163a88a508127245c528800b14b203a42b28a5b0676288c50f8a2b0916024c52c8a2709160f5a049c9c10eae29443bb81a5082a07ec13385fb012614841d288f3097629544e0875711f2000c06980c5067e1e2c21286b500fa1f0c31540c584aa202c06283370d0903a60058a570ffa294204dc9ab0135039e3e68a0314a223dc29789c1122e10e43ab87730c7618641ea84d5099a0ccc2fc40d58892116c1dc409b922e17e425386c081030184229400b8916002a02dc5270be1016645d80ee807737b406c400b8016296451383d6805f07941ac898506a900b665d8be314a223d40c680e919b2065c0d9400b80b236145f1854d1976033c05e802d1036156452b815319a229640058ded14aa193c67d843f084600bc0738cd90556363c3d88867010200b40058a5714aa016419d83eb08b6117c2288a59058a057420b803b14560afc0d5802700c21ccc042805b03c902067408c810302) (q (ReplayFast.packedGroup 6 0x164c001853500aa04840738a03098204940708659101101564868a5114aa000c29a8bf917c615a400587fd1902060432782931cca00540ae8e5514ae001425c8dd900aa0384071842104fe04ec31880711b0e03a4479882103ad01565288a550006001400a83fd00be0ad42ce86b50f660a1402a8285002a295420b8a510eee00141fe82b50eae1efc17c82f1060a096c229837680ab07ec111861f00fa24fc02a842903d201cc022847a80e3048c5f1854d0016207c3518697087e156c0ee83a90b0206d431b872d0fd6015c323869b1bea21746cd865080a7014c00a8a51083a017c002807114562962038c09502c222fc061890d05c6012c52a802b14b1014e00a89b5135e268c5288a530f06107402f80050c42137c08682750d12014c5158a5880a722fc0938a5100a60054002839100be0cec31082b50b3a24fc35a8429050a04dc03982f707c60f841ef832b060a101c1af838314ae01c202fc05f14bd012e52880e5009501be430806e80ef366c11a406f854620c4040406b810e19fc0424057815a036402b406194b2001c52a40578112002620e800880932184098883110b900f648683b30a8e162201dc0b70b8500de06a8a5e8067198c0a7401d891e0072016cbf918d623f4035801c805300a4347401d97f2210408880568037380c01d88cd118a134c3924015802a0acc0024015802a23bc52c4015802a28ac52c4015800a296400a89590f69005652c89591bda00cc52c8a2714a200b42b2800519f62f8c2a68037197602f45fc856900160e6c21f854f0972385400e801b0446048c45f890d0086320400a86eb1bb2156c29181dd1b3608d401e808318da040c732404394a2243429c88dd05d900ce52c8a2b006500d64888042806700cc002803514be1ed44ac8a588087229c2bc84fa806b289c52c4033806600b401a8e6514a2296432f877b0f22159451383e7131e0f5a01ec54d197602f4005839b087e3854021869d10c100ce019847d14b100ce08c8a53005a151c50780351cca00dc0028a51007a00b42a38a0f006a399448b8a5114b21e442b28a23099e1b0c024890d0a7209e417186eb05da178c2ce87d50fae258c20a861303e603f443d80f3137e1a5418b80328093001424588be807b114419d8a590f22159452a841f00c2243429c89770bce00f40e88049011625a41c6836f1155018601a8e65083e00141c8833b056200dc2288397005a151c507824f0fca22fc024808b00ee01bc22a8067090a0524442836302b601840ce4049811611440c1821b03ca08dc10c4043846a18dc396831910ba37d434d848b018900d601a847d14b100d601a802d0a8e2f8c2a68037197602f45fc8a510ad2002c1cd8917019e001452c865f0ef61e442b28a23144e28ac4c78e1507ce0e4419d83d7070e243467d8d9b0e8a237c6f6843f0f5e005450f85e313a61934153809b14b200b452880350ef600143c885650cbe28ac1f381d90de2289c19d8391070e243431989c30a8e283c02180490169026e6ec82350105012652887d50fae1e6408a4035806a11f452c403589162f8c2a68037197602f45fc8a510ad2002c1cd80cf18da012416c8a53006a296452a864f02d60b9432680051b36048c67d80a9020e010c6ec809b1456385204dc8a3097221841518e5501ed010e52a8a510aca00b43c8833b000a00dc1cb839108a2151c507891702120e1c48683b105c616944bb80b50faa07ec31681830bba05fc36a88de806b289c52c402d805a28ac52c402d805a297c5138a58805b001424580430916026c52b8037038a37b41eb8e651b362f8c2a68cbb017a206c067815319a22fe45288569001618244ab82e50c9a001425c80df19f6296401a877b06760e4430580c3114638540918e5501fe361c01687e710c20a8c07b8dd901da14ac3d2888d0269026e5138a58806b296401a8a2714bd00d60028035060e010a01ac03714ae29646cd815317c6153465d80bd10363344636810f0c12255c67d82ab1146001425c80cf05ca193470a8123006a1f9c43082a301e225643c78e651bda025c72a80f70752026a078ca2714b1037e65d8be314a215a45fc800b0c12054c67d82aa818b041404e80090112034c72a80f08097037c2634037823629640a38a510ffa29644ac8036807b0c8402588b0806f33ec5f1854d000a010c5fc8a510ad2002c364843f103e37b419d8a590972334452b8e150246289c6cd864d006e00140218e15067629543a18ded121a031401e403798d623e401b8d87114e395407f8e6508c20ffa062ce5517c633ec5fc8c8114a215a408f89d30a9a002c364843f103e19346cd8a59144e048c51180050972287c0628a59144e1e3c52b40c59cca000c07f85351b0e0a9c0738dd9046a020a01eca59143e29543278cfb17c61534002804317f229442b4800b0d9210fc40f8e15007a37b43268d9b144e245c0918a23097239540628a5914ae289c3c740c59cca03140c08c80818b0a4c07f8d8713821cec4098815018a1ad2092ca5102521384212411f99a2049452b40839caa020c08f40c7818e07ea09cce65021504de0028a51072204da04dc10b1bb2026c396411f8752047a09bc2b30e4d04c6443838a824f280c09a4121922e06f208fc6370e5a042e72a8123021503fe3e386510546025c07b83a91bb2160425a80fe81ef) (ReplayFast.packedGroup 6 0x1e9c0f7803e805f0054000804f0c16082426889c50cea172448680a7061e192c435818902a900b60e2807e8057151c58f89d30002243400c85d70faa251c019802193f6215200fc01514a6295c0e28399009a014c19d808102560eec3128113057e117c10b807b0d7d006e41e872d00de18da00cc90d05d9004600f80190739002652b8cd11179000600086fd14b1000652c8001002a107451587ec800329645158a59002a02ec0158a2319f6018452a8007197600446358bf901f20e6c21f854f190223f419d801b050a0234228839506b200b470a8001122e048c7328a530cbe270c6ec841d143e019c0528e55088601d46f681e30d4e11cc06d80cd06522f9460680350d3a156c06480770136002470184e91b0e233446284d70e49000601589171cca33ec52a800719760224640801114a629644e18c6b0d3e00546ec81c7038a07340e4803114ae333c70a877d0c660e5419d801b005a03042e485a705821074142802f020200043bd8387088610fc1728d8517ca37b401e84e90846008402c402b99f629640618a55000e114400a808d19760224640801114a631ac34f8dd90056071c0e281cd0392295c66780311c2a1df41ca833b005a03042e485a7016a0b041ac841d005e04043af877b070e01a421f82e51b0a2f946f6890d1422108c01080930dd6057c0da84e9010500ae19d802a806328ac52c402b88a210740434011883a031c52a8007002a004419d801b08a209040468a59072a030c2b2857b008200c431780a31109004652c8b01018e0cec52a80070036114400a812b14b200443c88a5700fa02942e48a2b0fd900460638a55000e0054095833b08a20e540468359012600b400d8241197601846408e5519f629640918a2b1b3638543f681130cea02ec0008011014a24345fc8d8500ce015c03e8ded104603bc0e3806300ba057c52b8ccf005e02bc44e878d0a8e00f421f80a90bae00ac3aa409388a20cec52c8015072a39940438a2b038e071444e8a57022619d45078547000212bc0af803d12d200a202cc1b5010500266ec8131110e0164049872d0011031e37e8a5880f71004425400985be0022016c08d08a20cec1ca802c80eb044c03c807e80c707142c8898e801b1224002800d00c5012e025800480c71224002833b08a2016c03a404b817e01ea009c0130676114424481c900e900c601883548023004400b804a803b0074031403b80760012062c90b06f102de2f580048037006c00240b58a320016002801481630d2426d40af8736153c3c4409d867602ba012c7bd1382245c0798167143e00940fd405f8c5a258406340098fd6160404e80d300be0022057c6fd14b102b60e483468113320452a80070bed01866408a55000e32ec13e400380c2000a02fc05f0111020e02f80828157017c09c409d80be0272054c05f01fd027e02f810a8137017c041409780be227a04ac05f0161022e02f878e810f017c2ee408580be13fa040c05f07d501fe02f830880fb017c222407580be1cca039c05f0b2901c602f83fe80db017c2cb406980be09b2033c2d300bf289c52c405d94ae14ec0998514805b00b41ac405b801e004416787488063027c0184053838a0c8418d805280af114419d8a110d8e19bc52b405594562962029c151048204b4034400589120012025c32f0dfd00b6057863c8043001c65d8bf901de182401084fb0c9e00b2018c359006201d4346401d97f20072024c8b7120a0e3a023c331122e11da022c26105ce11a2021ca57141e0ebc0ab4007800e000a01bca5b1b0e12e4235855c805f02f41cd871907b61d3a010cbf9197600d4155848f00420b82015c58f008e03aa013c11d067a1f8438b898b120d006e1ca863c80170234123845703cd001e0038a58800b00145138a58800b0cec00a800b077a001452a80fb14a62964136846114ae197c528877b00560f5c3c8898e8017295452c800b0036005400282bb01560ecc01185f5097e1ab452983c5078e017444284e303da0d1c480807f0b160b6a00dca59144e0cec0058a59004e042400d85470f22283c48b8a510aca005400288bf121a010c46f862d133a059c10c402794ae006e00181c5000a002c52c80150046294c1cb85f507c212fc20b82bb08a20ffc01b845f003628ac52c401b82c20afc0d5817d008a1ccc03381ef03ea067a005ca59144e002c0028015022e0252005ca5900560cec0028391002a0aec0178a590056114419d80050722399400a82bb14ae0ffc222845f08b60f841f283f1001601b400d8a2b14b1006e15f81ab004d002e67d8be30a9a000c65d80bd17f229442b4800b073610fc6ec8cd10c12295c0a982ab1b3608d400a8ded0a9e156c00284b91146025c52c8a231caa245c1c882bb0246294c635877b0cbe270c24e87e7009201646fa82df0b02012c00d8a2b14b1006e70a872d0fd6015c323869b00b6380400d84e9112e23fc498402f94b21e4448b801514a2045c4d58387121a237a013c00308a200541cf8027005e06e2025ca5314a218742218285097900ae00a800514a2030c2b881608007296452885651456000c20e805f002a00145288095117e24341718a550056012a001ca59002a289c5158a5100be001404a82b5083a22fc4868ded07220cec67d81611c2a15945118a1f136a26ac4d989af1346014c1fe8a550b72))) (q (ReplayFast.packedGroup 5 0x7d40f781a0802f004467d80cb004a1bec52a80071976320400a802701762fe407780091b3637b400084b50112018440d843f0f5e1934451806b10a601240108a2b1c2a287c511841d18d623f40458e55002e0ea401c801b0155009e37e8a2b083a00543f64025800200444298025055a1bf401081c5083a005448b833b018a220c446838f115a21543e789470d0900962ba80108043000400888531602287c51180cb14ae1bec2a2802113a61e442ba8a57141e09cc257877112c20ed445640218002004452b8a0f0a8a032c37d88530aea1e443348a2b0dfa107400a8685095a0cea00ec12b0ef9004620e8010802f245c000897b0041004637e826314aa001c00080150022034449580431382007452980250dfa33ec0308a55000e32ec00e82710416005452982c7015e193c6368d9b038a24ac00f801701b9009623b812f1169007e37e8a2b19f6018452a800719760e6c21f83471caa000425a8ded1c2a320400488a300d600b41d4801f0e5a18dc037883d0076092a00fc6fd0002005404f80ab0c2a0cc44aa858d0d0a012c3e787e8803b366c00087cd1382395452a80070dfa0714495820b096a37b45158cfb1c2a287c5118cbb0112018464082090c2e18cc0ea847700a2334440d8027087e0b94326801d0dfa28ac49580010f9a185c4e0847703aa076c0e2820b143e288c00a84d706760e540628873110219d40c3890d12a60dcc2d687610d2500761a7859d0a562f9407a8009114601ac1d4801f11462954003815319f632ec640806f0fce00ec00e401f8c6e1cb404f80ab008e021c4aa80b1030d005e00386770f221e14330821f04d1004637e8a2b002a004405d87ec8023000411881ff0f7a1d6437e801706761cec6cd81231caa29540038cbb0dfa28ac67d806119022fe4077854f073610fc529864f18da23f401a855b002a09046f68e15072a1fb4228812b0cea02fc31f8025038a004404a80710c4a39940fc80a9003e3612012c9c1122e287c511800114ae1e445078547003200ac4b081670a25005e37e8a2b0f7a1d64131800104621324277873b005e000411887bd0e7628ac0ff8a1f144600543c88209009e00ac00b8a23143e000411887bd09921cec3c88209005600540278547141e09240ff86fd14aa001c01880b1085e0d1c21b81af0092017c048808f00f200943d3803f03e2144a018c1ff14561bf400a860b017e02d4256867501321bf40328091011e01e40ce87a7014200c41008080806329540038015010210ac05c803f04be02cc0224017813a19d400b8084805f295c124833b002a295400381c500ca00b404080c508a200bc048808f00f2) (q (ReplayFast.packedGroup 4 0x3994228833b09720acc1cc8e150002182c3a187cf0186395409180110012006437587d504de0aac3048ccf038a01c403e81f903fa18940058075047a035c052814a8027003452d800714b1003e52c8a2b000a025c0078112801b0cec006848900260f14228807c802700540078012802b1224002811314562962006ca5509122964002800d00aa005c0e382cd039a07240118a530eba0b1c00a80ad0f9d005e244800500fe0f1c1e28055022500362448a59000a0cec0068a2b00b5003605b8a5714b21e441628451067600141ca808d06b212240398a11001a071c324862f095a030c486854702be169402e80290faa07ea006ca59058a28ac006401594ae151c3c882ed113a283c21a87d70faa057c3ac8589132d004620e80a8800f000421c8a55000e32ec0308001002a0044103841d0dfa33ec00b8a5318da09c4327839b0a9e10fc48b8d9b0c9a0b1c00d8a57003a001c00a812a803b0d1c31f801f0f9e215439588808037004400b8a530dfa245c20e800110a6006c00886fd002e29540038a53002a28ac103801c803715d40e08791141e15140008853002a295416382070036295400380150255006e1a3863f0f9e1cac0c7887f0c81005e00885430dfa0094010841d002a005c52a80070482071419d845100da1db4312816d02e2) (ReplayFast.packedGroup 1 0xa590dfa004c00082b1083a003a000c41d1bda33ec0018cbb14b20034515800500260b745fc8823017a3204077839b087e366c00380371b0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a000804000000040008000000000000010086080000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a000804000000040008000000000000010086080000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a000804000000040008000000000000010086080000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 79, 85, 86, 91, 100, 159, 174, 206, 215, 229, 231, 235, 251] 0x80008a000804000000040008000000000000010086080000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
