import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xda1a432825) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e2344668c9)) (.fork (leaf 0x102175) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1111a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c631461883)) (.fork (leaf 0xe21b43282d) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2744d895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5a034)) (.fork (leaf 0x17a2b45582d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746a89d)) (.fork (leaf 0x16224447889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd219c32863)) (.fork (leaf 0x1762d459893) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a839)) (.fork (leaf 0xde1a433863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e635469893)) (.fork (leaf 0x1021e43b869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45582b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2744888d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc48831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61bc35863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x18620c21803)) (.fork (leaf 0x1de2c45788f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x2023846f8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d459895) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ca1d432825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61ec39853) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f62f45d83b)) (.fork (leaf 0xde19c31827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c69893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a232462889)) (.fork (leaf 0x1021c434831) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844f899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xde19c27847)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21b43582d) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1942682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14227c1081f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd219c32849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x6b056)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc39853) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c629451883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e440879)) (.fork (leaf 0x16a2cc51833) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0xde1a433827) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1762744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1021c43786d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee35c63897)) (.fork (leaf 0x2022043c861) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3346284d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2e45a895) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10213d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021f43a83d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3346588d)) (.fork (leaf 0x1e61cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13625c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235462855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d234464889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x112a23) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x102159) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432855) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e63ac71863)) (.fork (leaf 0x16e2644b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xea1a432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a453889) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1be27c4d897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf616c1d81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17a2744d88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15629451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459833) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45a839)) (.fork (leaf 0xd219c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c4568a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61ec35863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x202384688a1)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe619431843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4781f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x104a07) (leaf 0x12e82c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a32c6288d)) (.fork (leaf 0xe618c29833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x134838))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1bc33847) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e23c4580f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda1ac3284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13a2540e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114621440))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2f45a895) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea1b432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ba2844e895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a839)) (.fork (leaf 0xee1a433827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e434839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436869) (leaf 0x124818))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda19426845)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3746684d)) (.fork (leaf 0xf21d439855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722d452895) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11a804))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b635469893)) (.fork (leaf 0x10a177) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa33462845)) (.fork (leaf 0xfe1bc3384f) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2544681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a62cc49883) (leaf 0x110619430))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62cc49833) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [73, 121, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5602c)) (.fork (leaf 0x1622b4558a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3945686d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b235c6a899)) (.fork (leaf 0x15224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394668c5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b899)) (.fork (leaf 0x19226444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5b036)) (.fork (leaf 0x17a2c45688d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61d439833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14e29451883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a899)) (.fork (leaf 0xee1a433863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44888d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1622bc4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023846e8d1)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x10e1d9)) (.fork (leaf 0x13a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56831) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x102a03) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc5582f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61ec39833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce18c23827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63bc758e3)) (.fork (leaf 0x17627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1b435865) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a815) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1a432825) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e234466851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622a452889) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646b899)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219c32829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x72064)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15629c51883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62d459893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722d44c839)) (.fork (leaf 0xee1a433847) (leaf 0x11b806))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x20220438861) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822c457891) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61b435863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10613d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61cc29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x1d62ec5588b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc31833) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11218f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x112a23)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d2394718c5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xea1a432825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722a453889) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1121ef)) (.fork (leaf 0x13e26c4781f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b8c9)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xf21a433865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d63346588b)) (.fork (leaf 0xee1cc29833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16629451883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d454839)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762b45588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10d1c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744680d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x2022043e879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x15222414809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21a432829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be3646b897)) (.fork (leaf 0x1021f43d875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a625449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc59833) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235462895)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3282d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x122894))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744a81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61ec39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62bc558a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232463889)) (.fork (leaf 0x1021c436851) (leaf 0x124898))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21b43584d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc578a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x10f1a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43b875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3382f) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be36c6985b)) (.fork (leaf 0x15a2744888d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61b43582b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2023846f8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d4598a5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1422744d895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5702e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844e821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43284d) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19224444809) (leaf 0x130830))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1101a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13683c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2c16282068107020c2fa8b4687eb2cfc0908497053907a64b581e912e10fce579880a87d3084c3e386db0da50f4e090843687a31f1c5698aba879f1e943d583868797084c36d87250da50f261228ba5047d0f060cd8b3e876f2c245668a7f16510ed6427885716b10ec65698ad706b90e465a4897115f20f64274438792f20e1a1c7c9b3135a2d621c6c3af072a0e2e19e833f040d0e261c08949070f25f41064385922224541044381968e25140f8894886fb0cec1bdc3350662081a19dc2cf056d0c7e19d8339040d0c6618c831f04150dae7fe900c855b0ab471b4359855a38d21abc2ad1c650d561568e3086a70ab4717426384c635121a7c2631a850d361318d408693098c69f434784c634f213ec27d1a6d0d1613e8d34868309f4699431784fa34c218ac27d1a5d09fe13f8d18861309fc68b430584fe345217fc27f1a250bf613f8d1085ef002c68442f1851232da177c28919690bb61448cb285d70a2465842e784f63252140c28119090b961408c8285070a0c63b428b850631d213bcc67051609dc62c42c18516315215fcb3b11490af659d86fc85772cec2dc42b995a617c440142b7874e0e5215ac63b16362102159c78b0dc21d32158c6b50d6e2d62156ce2b000238b2153cd1b0dd23472152c8191036207440f820d120a24245ac429d832e2cfa14dc9f513ee0822149cc8d191e0a3e2f98b40850b18245a4427f9a1a084c687427d9a5634b4091c6f902462cfa13ccd1b171a3472135cd471a92052e0a58157167a1c8459f42639a72087469d425999f633e45c38cd081b7036c672400b801633d4672825b00160a1c1448cf504b2329c65b8cc900160a2413d8cf504b233dc66e8cdf19a2331465a828f1949096e65d8b83197909666728c9d16ee327a005c29304c60a2465c828719560a1464d8281191609fc12d826b04f209f412c800b2016402460d400b801630a212cc259186d09f613e8c4084f309e4627426b84d6317a12dc25b18dd09fe13f8c7c84c70a24143827b05020a0c6668ccf197a32dc6538ca9193e325c6428c77053609dc1318c5718b2314c623810d18890a6e633868118c50a4e144828704f633846718cd1051a332465b8ca9051f32546468b75191d0a366688cbb16fa32f2145c28b1886083c622428b84c6311a144ccad042a32ba143c27b050a326213dc287051209ec13b826318d231ac6318c5718b2314c623810318890a261418c78850f0a046434285850a0a0c13f8c7a850b0a04644428398e2000c639428198fe0844640427f84b609ec636425b84d6096c62e426b84f209ac626427984fa09e461f427d84fa09fc8049007183109fe0058c2684fb096461a427b84b609dc62d425b84d6096c625426b84f209ac61e427984f209ec8039005182d09ee0058c2484f30964619427784b6098c624425b84d6096c61d426b84d609dc8029003182909de0058c2284d70964618426384b630e4131826b20023ffc608426b8016307a131c2591859096e12d82632006400460942638016308212dcc2f04b32ce4615400b966a3072004c009179a002a12bc0091796002a117c0091792002a114c009178e002a112c009177e002a003c0091756002a002c00516d2001a10ec00516ce001a10ac00516ca001a001c00516c6001a000c00116c2000a109c00116be000a108c00116ba000a107c00116b6000a106cb3b166e2d52105cb39166a2d4a104cb3716762d42103cb3516722d3a102cb310015080e57f800a84032a4c00541ff951e002a0feca8d001507e6544800a83ef278c00541f59176001a0f9c8b7000d07c6459800683db22c400341eb915e001a0f4c8ad000d079e455800683cb22a400341e3910e000a0eac8850005074e441800283a321fc00141c990fa000a0e1c711000d07063868006837b1c2c00341bb8e0e001a0d9c705000d06be381800683271b3400141918d96000a0c7c6c700050636361800282ff186c003417d8c32001a0bdc617000d05e630a800682ef1844003415f8c1a001a0a6c60b000d04de2e78006826b173400341338b96001a098c5c9000d04be2e38006825b1714003412b8b86001a094c5c1000d049e2df8006824b16f400341138b1e000a087c58d000504362c480028207161c00140ff800e161400240fd800e160c00240fb800e160400240f9800e15fc00240f7800e15f400240ed800e15ec00240eb800615dc00040e7800615cc00040e5800615c400040e1800615bc00040df800615b400040dd8abe002206ac55d001103462ab8008819f14a400440cd8a4a002205dc523001102c62908008814b12bc00440a187a6002204fc2c10009027615e800481370aec0024099856a001204bc2b1000902461408008811709ec0044089826e001203bc131000901d6096800480e704ac002407182520012037c0ff000101b607d800080d703dc000406981420012033c09d0009019604d800480c701dc000406180d2001202fc06700090176032800480af018c002404d80be0012024c05d000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x11c606083c5072d11a620b84298892112c10540af815e02cc103415f9206243410640898d3a057c34c407380e6022421e4421928a2d1a201c4f307be13a2101c1090831063e3bf8b3e81ab09b402ec13d079100d63d787ab16b100ce3d687b316b100ae038820a804f22fc1044025804a00ac02e8027061d00c631289aa805f3f2c7e6848315aa2d1a013c031167a29cc01340298f0e2f543c24027804e151c0148031167a21545a04029805200c401a8203006200bc01a820f0066009c0148b3d096a2d1406a8003003a152c38f8b190e920f145a4818f10f21d7452e829b0c06100c2388420831f2cf438f827116921d243c68791084e063c21884210c06082436d8b408577263c4c4820c84072cf438f84ac831f2cf438f82711692270c4e68469084a17f4301820d09ae082414d88d111a6063c55c8a5d1582254c4b18a83117a080c5ac4271918227d452b402980622cf402b8035000600a4012820f16920aec2148b3f08ae0af4263860715e6203413884aa85772cf42148b3f098e0aec13884aa89bf2e3c0ce44d784120a6c3928a56804f00ac012802700ba0c3a232c96f169111466c28d9a889f223c4a5443592ea2f7c4b741e3929a2d1a0e8c1d103c623ca013c435089e119401880350052009c5a4886f0c0e2bcc37a8b3d1016203420487d7038208f44308a73084d10d60188b3d14e611945a48607089e21bc57984b5041e135c4b8800303d208340bf88110fae10d43538027005200d40188b3d168a0f14230869f0c46114425844d795e624a4221845b0dee202a22fcaeb08bd1146430823c889f00c459e8a7308ca015c0188029004e009401a8003041e114422744ab967e06845c883c0889f2cf422788551681113e5a4860715e62cfc2278457057a10d440782710fae08ea227cb3f057609c40d08b9107810af62558b3c85772d145a48607096a0aec5798b3d1252110c22d844f10150aee15e87010af216ec15d83c508c10af65a48af303d225c4106817f086a204409187d30579113e0c8844e88a311943e88031167a212c02b8035000600a4012820f16922bcc25a862310d6181c267880b02460684074869f0d4e08340f484510885133e59e84570956204a232c031167a29cc0188b3d0852133c01a84650e3e12b2232c465099e00c401a8b3d0852109c5a48003041e00445a085e50bd61b6c10684430412222c450829b11822222266c8ff0999119625a8b4500622cf426783c5078611945398031167a00d4214871f095911960188027004a00bc01a8b3d00560174001820f14e62d2459e84290862271c5a3849f066e27344e184650bfa1c7c3a4878d0f2210944b8898b16b221dc230876108cd119659e84290862271c5a3849f066e2d244e689c3168a0834232871f0e921e343c8842509460c441578a8309ad11961068b3d0852109c21889c7168e127c19b8b49139a270c38f87490f1a1e44232860309be138c34184e089c72d242128b4508ce2d644c38975055e22841888209094206343bf44e18cee19ba26fc6750d0219ba26ecfb504523eda26bcb59130e25d226acba10479133e014802500ae131a229c26508a5133635689e6898f2cfc0908265034113161068895129912fe1cb8bb9072512f675f8ed489773cdc1128f38895f3f5c25d4459924a24b41c94421967a1c7c5398749095a11642108a5d083e0a6c25785e1041908be1178fe0897708bc7ef449989322d1a25ac9dd169112c659e87570ece1d22257c1e503ce23c2238c6430c9a11c45ea86a083b7076c2578b4085470a8c5a544af90362052256cb3d0e9206f43a3442182f21082255c1c303821d12238c6430c9a1a7a210c4210419115e2388b3c880700c459e8b4516321c7c53980350806115c52e84590e9221545a044a98c3e177a253cb4509360c4224fc9cf13720e52219c423086610c2210c42103e623c224cc361175e0d8a210c1790841124e59f849b0781123652d8c0f14b1122e3c6879116b111367bf844d1f01120e7e584fd1f9911ee4c58b58845f3f6c1178fdc88d3118459e871f169229cc4e189cd08de1d243b08a5d08d211e6495829a88e306bc0d9874488b31d843ae846088af2d240188b3d0e3e29cc0178035000600a4013820f001a27dc14d84430c3e177c3ee824510c210c433787491386273435586a708c9100e5a4802f00622cf442580350c4619bc35386ab08b227344e18057000600a4012820f001a2c7420184570e3621b442087d9088611945398748888724ac221446f8c92195c34f446996921e343c88465084a25c44c58b5908cf2c3c599446596921e443c5842503d2083222bcb3f0782126c2538a73162e0a6c22b44618d322f8c34d445f95e22d6222dc7d50fa6082222cc84b0c46199a22bc72914b91156315866688a7073c11d44239372108a228c723089f06343a34443925208220d0c1a1167d10d640a8bf9101910ce42a8b4082f705ec0e0820c8863199c5f18664885b273c4dc8396885321545a0417d82fa0832213cb3d0e8e2fb43a2442595d22bbc5ac441988322ebc20d4423938e273c5a38333072910860f8820c883f2d244b98c0912d90e261c48b46862724c43ea862b0bbd0c3e5a2831317620c3a189c313168910461e28b44881709b412244098fa20fca201c92b0c521f6c2ef43ff967a1694539874687ef)) (q (ReplayFast.packedGroup 6 0x17ce75a85e19d3e14fe74485218a1639d21a4ce4706910d067228340862f390c18b451f9c7e0bfa285c3530a3e148471e850b1c9914862908e5a8a3f147c73442ad9c1a0ab2175ce0b05d50b9670482e48a47381416043538bbe0d4c2918e030a7e384a291c5231c41177e6f685dd9bb2176e6e185d99b5a175e6cc85d59b060d1e6b6831584d6356217eccff051509ae288826b068e0c5468f8cfd05f909ae1358d4a8a23339c287ccbf19a5065e629819686d731440cb42f186d60bc42878ff285e30bc47fd436b86d614442878ff08a230bc47fc44dd89ba3ecc2888fa889bb13747de45258a4a3ec42888fa68a4b13747dd435986b23ebc2888fa486b313747dc435786ae146c79a435789763d0a1aac3550a363cca1aac4bb1e810d361a6851b1e5d0d3625d8f3c86930d241a6850b1ca90d362908e628693147c738434186820d242858e528693148473043418a3e39ba18bc3170682142c72843418a42397a18bc51f1cd90bfe17f83170a16393a18bc5211cb90bfe28f8e6a855b0ab417f853f1c350bfe2918e2885d70d64175853f1c310bae2918e2685cb0d5c172853f1c2d0b962918e2485830d54160853f1c290b062918e2285270a4c1a680ad1a460d02149c26b1a9d0a2e1458349062e0bfc690428b84d635320cbc2eb032e0a4c172828b05821492208c8c3119210441c945d382920bba298c257160e2ca220ecb4b15ae2b4c298841c89ef12d44ca83988203084c1ee810702010a5e10784f684072d2c22582028523000414b83db0521119e109814f023a0402004c00908cd174610884a88627084418941db839e076a159c2b31679173e67d86af19f117363348bd90cdd172e11e8b99048117265a0880117b61ffa09cc21d0896045c0d28109027107a60f48b48883310645a540a3842a028a2e3c783167d17163c48b3e8b871ff45a045c18ff62d022dfc801168116f63c38b3e8b771d3c59e435d86ba2d1a2dcc0011111001600288bc8ab7095c2ad45ab842a18722d3c94b168d16464b98b488b1f25b45a4458d928e2d1a047c2851672023a046c285167202322c5c001052116264a48b468b0f000c2e84585844a279a20ac4151695160e109810086b70d6c5a3435f86be2d1a1b0c361168d0d961b28b4687ab08941ea436386c62d1a2c0c21d0e2d01e610880788aff083c016419d833a2cfa161c005058515f620e8b4a8827104c5a54417882e2d2a20dc41b169512ce10e8138845308a4259419983322cfa0c4c1891679060e0c18b3c830b061459e4187830e2cf22bdc2130da50c361868b448af31d2c59e45778e8a2cf22bac74d167915ce3a38b3c8ae3095c594430b86162d122b7c9711691158e4b58b48860b002459942ed8ff22d02141c2110bbd096e59e871f14e61d2a022c0450b562cf2056c305015a340c67c86af19f502b62b182ed19ca096c1768ce50ac602b41418cd7197e0bac0cb829305ca0a2c29282c118a22db4629425b99a2335412d8282815b32ec0568cbc8adb3bbc15d8ef08303060459e42df85ae0b7c103456b908e17c433545699afe1e4c6c043e387c6081a2b3ca5d18022952292c52518c90bb61768cec805f00bc7e84565805e3f3a2b1c2ed19dd0a4e1498c90832f065c6504561858e2d122afcb41103a1ff224ecfab09463eb2248c49d09222d5a190ce9b06423a722aecdd51042375a2accb4110361b84400455796822d64297881f0ff9153e777897f1de115361bd83ab073514fe70888751c1d14f66f18dd51bae2e9a29dc39316f60e7229ac2a106b914c61508b46833f067c59f452f959a2b245ac452d96962b4c56b8b4705421052295c97b12ee2d62294c3a1077e0e72293c60707e50f1e24d814108d50cbe46383118b3a23ca17bc7250e560822177c24d04790b9e0ec81d7040d0a361e283c70c0e1a62144c12d026a23c2143c36f12fe2d1a13fc311168909f639c873b041109ee107859084f31cd4397820884c72d2c223841881b73a6c1978e9c801709e4293826304fa0a04694827f05de0b9c005827b050e0a246848cf91a1632ec14680db197a33ec31f8c8e81b7325465480db197a33ec3398c9e81b732dc6528cb51996337406d8cf085cf0b9c66282f704b23362177c2f704b20bbc66e8cf30016342a293c26b1aa509e66b38d650a4e355413c8d568a4f0a046928345069e0c261358d5085030c2429382ed19e60a041778cde8a4f341c1768ced19ca341467d8b8919f10bb61408cdb19b20a34141c27719810a0613b82e7198d09de17685270a520a04141852504ed14a61498c928a4f065c6514525968a149463185b718c1149659f8c6300b63182291ce1d000e387a290ce57000a396228fcb451cca0b74733451b9e5212d479545119f4229d47d1402f969600ba287cfed04ae3fba178cff500123fda177c2e719960bc40cb8287194d0b9e177850f05260b9a287c1971949142e5a28e4b055e3922282c117034a067a0cdcb3f0352012c1e04197993a0a1464f4071967e065c038819a8a0323d447d85a303ca083227fc7ff168113de31085990b2113d630f8621041113c65a08ad30ff513b65a081bb035e1fea273cb41026e08340de81c30ff5138659f878309c2139609b820c89c71fdc5a044e1967e063c0d9878289af295c5f88a5e898f1d2459e40898d3a0224241c6a90419) (q (ReplayFast.packedGroup 6 0x35cc6c48d8b1afe14640b085cf06d609da3aecb410eba1d123cdc41b082e29d43b9479984da08fa36ac2f70da91e264fa877e8f0f20440dd880a8f0b227420b478394e6295a3c0c1e302f21082051c0a304151dfe44785b88ef3098413986f88ed702dc5a48b450dc60eac5a3876b0ef22d0456981cf0e8e2bca3bccb4116922bcc05b86e3075e0b8c1d58b4715a61d1c372853b096a0f1430386ef0ade2044388881911ea29bc532852b161e00245118ac48ed702dc5a286e307562d1c5a4876b039e2d04569874715e51dae05b86e307562d1c5a4876b15a62d023b9c89d0d851dbe129824d167a29cc159476d85b60b54103476b816e1b8c5a087490e991d9e0e581cd040d1d8e126813d047d1d865a0875d90361cb23abcec51d991d5671c82a31c751d4e78c82e31e351d3e71c889d1c751cc65a08b3f0292057459e82070f1600042de86f10e611be622386f88e9b0eac17184c48e9709441258b568dab1b542bd474995e6181c29381bb10211d1e55f8c0f15791c9e40c87268e8b2d1c129824d02fe2cf41068a73112a23ec0f981e28e832f4c47c473189da17a4104472d9682094c12684ff0dc22cf236bc2090dae15ea393c81f16b11c8e7738efc8e4304dc09585c48e2f01ec03c47159a3a042c68d44e181f203b409584e08e27055411d40b580aa02d2388c12d024a1a6a387c3ab072904be2b9812f0ae91c3617b8a568e172cf42d18a730f1e1c2612d870797ce131a382c253049a2cf42d18a730dba1b0c09b888f05ee131a380cb4b1692158c2b7897b0e022cfc35282b10e0a0374133826110162d5c09182af0922111421e470584821b341298703967a168c539878f098d0ac659f85b105621a6a380c5cb04a6093459e85a314e61b7409b86ef098e09b40a5823a8dff3d8c7bb8f8a8dfb0a1c10546fb868a12bc30846f9888a2d5a377c12b026a1a6a06ac24d01a91bb60e786c517c2076a375c81d04191b9e1378b568dcb0b6c16a82e68dc70e645db83948dbf1c6438e82088dbb168c53986d991ea2fec47b41f583ea16420becb490c0e15bc0f4817d0d3d1b4e40e88108da320742ff88108d9f000410446938b4223d4349813517ae19b2366c23b172e0902365c5a311ea1b2609b84c68a1f03e428785a3054a23d2363c59704f50ac659f85b1025a04cc09a85c711ea2a045418a6f05611b1637a881b1025172659e86e10b92206a361c8f3026223ea262cb4707120e1c2f784c48d831684354866c8d7f0e1c10688950b4d1ae635385fd0d3d0f1e23b83c68d6f180c141448f891e11aa35ac9c70b4a17c442a86668d4b1c7c39b82ef16791a76125825f07910976125825d0481076e37a81da89fb2b9c27e8b468d2704d409886688d1f27d414d827d04f51a360e7824683fb07e40fe8a5887c7211438d8840831313cc1f14183967a060c5c581888d0f12545a246858b3609ea341c59d04f51a061ee83db040d19f608e85828cf71ca4420417f968e17bc2e1817f0b1119de27e84f3157d091e05b824689bf2cfc26f83c087c713f455d43e187c20f8a05ac037016a04fc2bf46758532162a08dc11b0b0519ce1f883ef040d19c60d281a90415198e27984e88a6b2d1c27e8b4b168e0dec1d38534848f0994126813d048d13f627e8b4a8cc300e40ac857e877b18cc14142e3877a27245a342e185c20b8c10346138f762d021dbcec31d99095e4db825710ae0eda304cf5b1edd0d367a58f1f069917e677a8f088be73b2477245e19d923b7a2efcea11d6d17761608e8a8bb739dc74545239cee3a4228fc5230a3d17666ed8dee8baf376c6fa45d5868e37122aacdaf1b89154e6d78dca862b0c546cd405380a635d229fcd5b1ae914860298d6e8a33356c6b7450b8a16182477b450b86a617e4770435386a617cc765435385fe178475c42ff85fe14fc75142ff8582148474642c18a160b0417f83531c81142e2858e788583144416085df1c0d144628885dd1be1144626685db1bb913361a385d91b8d0d1e1a385d71b610d1e18a85d51b390c5613583471b0d09ae02983151ae1014e17e826b1ab900b6007800d041e014c1fb802c844b270c11284cc895324ac2f282110f96180c254450f90ae095c4e28a7f15c22ca21e6cb21132502561e6809489bb155428c43798aa60de213bc2770c250a2e13b8ce90516144468042fd84ee0bf42878cea805f137401745258a4a00ba306c5250c19197e7be8f908cbb3dec7c8465b9efa3e3a32ccf7b1f1d195e7a98f688cab3d4c7b346539e2a0d5a328ceed1e05193e7758f028c9b3bb4780464b9dd63c02324cebf1dad191e74b8eac8c8b3a6475646439d323aba320c3491d050ab66fd82ac8c7f37f415646319ba6379a30ecdd11bcd186e6e98de88c3336946dd46179b4e36f2149c2931b2518561498d90801736440058d7a8c2733a417e42778c2609dc6614613997e335a178cfe505e118467f182f0869f3f947f443459fc63fa2056c0ad1af10c260568d76852702b40058d7c85030a4c6af40ad8c220c241a78345015a0a0469346118526358a307c2931ac10bc67f382f0845f3f64117402f9f9200ba306cfc7005d15967e285648c173f0c2b244dd9f3e1372292cf9d09b9146e7cc852486b33e541ac43579e4e0d5a1aacf2506a912ee79184bb0a363cc225dc4bb1e7d182676e85f99d8e) (ReplayFast.packedGroup 6 0x1254235476f8c7216cc341476b8ad2355a3aec0b70e1d16460f381f30b211d4e0f881e50b211296252849714b105365a0881d0abe0534408474d82aa055c52b40d5815203523a2c20904f218e42d9827a8e830eac1cf47318c6a18e4104472d83e6079c2c74721967a1e3c38f87088e2f26c43b94713924a1c12385c0370afd04a609481330d35043636d857282070434081869883eb1a7c093869883d707ac0fa470595e61d1a381c6a90b421b04369cbd70cd117ee2fd86d28e03240453288fa8df72d1c44e85f108411bc65ec81e2808f1a9c2fd869e804b0094023857e8dbb125c23545d18c02174236bc8550b4a10c2367ca5114962ae2364cb3d0b4a29cc17b84ac8d630a642fa41ed91ea07b44794645967e015459f84a10242054c14e42b3967a1c7c159442b841209e4378842a8c2f217442a823f027a2cf20e0c2ed0382170a2fac2ab0b1511960f981e708c9174e01d857e8b8b027c1ba820a8b83181c23044eb89d613a22dec6b30d622d62298c24d029208fa292c74111f51456192820a8a1f141c5ab44f18a1a13a2159cb3d0f161b841598bd30b75139e043871689c311b45ab44b784ca1c4a231c78b041910ee5a48af30c0e158a21ac44d1f150bd616882cd0ecd0b8e7b98f86857335fc0db8d80851715a46b5851884ef121412cc4fb0ab507be5a085c117ce170a0dec1e511ed06b613b82590515002e05b800b0dc62d120c7cd7f0f5236020c1c6e110aa0ae20b0cd7f035a3602041cb3d041619c401e818280170eac5a3800b15a62d02005cb4900161dac1d782e3075602dc0b08b3f0d4a020c3818b410ede1d32041cb41001602dc5a2876b048209a411e8b4916960ebc1d582e302c22cfc352825d168e0ecc1d2818f15022a0c17a86f90946094c2208123023e04640f782ab05520abc3c4843b0e9a2cfc5a384350856083c2d982070b8a01e40e181bd0105063e0058b450ed62d240c7443b80061c8410586dd167a051c38b82068107020c2784435968e08442f482070b12051c59e8a730566215c427852a88570a6c36b4407886a2d220c7c0b7048209a41d783ab05c6058459f86a504ba0ecc1d282f5031e0bd405b824104d208f41d783ab05c6058459f86a504ba2d1c1d983a50b6216cc3a68b4b0df2101c59f86a50ba6056c2318b3d0e621e2c10885bd0536048c378843d04120abc3bf4407891a29cc59e8147028a094c09181ef0b7a070c0de84f10bea17a403c829b040e15ec367418f831e048c12986f916950bd628a850d0e8d094e21d8bb1087d05865a385cb04ca1d8c129823b167a2d040ab8a7302c21d14158c5a30d921b720b0cb41167a094c39686e1038615d206ecb3d0dc21ea42ba407b92fa17f42b7400b87562d1c0058ad31681002e5a2875d075e0b8c1d58b470ed602dc2738b3f0d4a1c0c11e85310e8e3acc5a48ed905620e4c2708a811506128c00584b701ba10ac15482af16820ebc1d58b4705c61e6c5a48b4b00f60a144088465103214ac5838a6f0a1e1b0c59e889d171615f203dc0030e162d2c17183ab168e02dc0a2876d00f201ec041820b084204243c240dd96820ebc17183ab168e02dc1d283b309ce14c43a385031692037414288110e02207c40c89d516b22c1c537885b0ae1037605b83af167e1a94381824101ba0eac5a382e3169614c45a4823d00060ecc1d287a108521be4003860710221c0440f89d50c8a2d62005cdbf016e0ebc1d283b307562d1c1718b450eba2d2c3b584e71ad22cfc382800b1b2e1a9429887471b5218645a0855d0c3a13a47598b491db20ac427084a3089a3dac7438a8315020e4c16c8f930a9e3f547ab849d0e9e1d4c7618e7319763d147828deb1bfe08f412082ad0c82149417a82af1d36191c25e864b0ca6195432c8617050a0fcc408846502462064295843f160e29bc3bc84070a1e339468d8b3d1aae0c240b08d8d1b46367c6db8db31b9a37246f18ddf1bee37cc17582e506820c5c73f8e7b1d263a3c75486fa8c2f0ebc17183ab168e2d2c5a48525055e000c05b8617087e10a4303881108ca2064322852a8e0f2a7454d8a568af31c1c2bc47a18c2e10f2381c253049a1c0a37dcea51d7a1bea38ac3450c2119165838a6f0a1e2cf40a287170ed9185e09185268a4b10dc091852689c30ebc1d58b47016e2cfc35284e10dba2cf41268dff1b2e2d2c38a8d571b7e0e4c2a785311faa3d5c24e8f6b089a0ebc73983ab168e1d3c6f58b3f0e0a35a41848d8d1b420a046b98d891b3e36e400586171b9a186c156864109c23a7416c8f930ea63b0c7a28f05168236a42ae8db31bc637246fb8ddf05d637cc1a082e51cfe0c5c3228e7b097a3a543258ea90ca63af432a8ed10cb23b9c77e8f1106aa3d447b18f771f16146c292822f068a1844257856506b23e1c7b98f5f1e9e12ec7868ef91dc63b3475d8ea51d0e3a3a37dced11d763b9c7668efd1dc63c4477c83551e1a3d4425d8f631e9e3ddc7af8f8b1ee6146c7c3852506b208bc2b286fa8e0b35fc3d08d8085632d2425a83c50c0e15bc4bd82b08a632bcc5a444e781f203b42e58253049a1c145a08b3d0bd2168c53986dd0b86139c29884c71212241440c82a508be2c3c5628a370012276c5a4475d875e0b8c1d580b70ed61d742e58b41167e1e8c3628af316911e8e3a68b488f3b36ac6d941618502)))) (q (q (ReplayFast.packedGroup 6 0xe9c1ce489382ee224a1f6c3eb07da225a467c2f7052d232e46588cd08b518c611e8b7f0485186e318861b1baa375c6e68ba71b7d05de33481770ccd23263198637053522fe67287cd0359195e74d890b1d39195609a812b0d4104363858b3d041e15fc1048045021917262e48b4086af0d5c32b431786ae1952172c2e5062d0c261848d8c8fff02b46c746578ffe195a1a4c7ff1ec90d061a0874f06923a1245ec3411d0122ee1a08e7e86ab3c4c1aa48978186225a45ccb4915f1128e2518b4490bb21745a048a3968e26c444788bf0d860292443c01511451fee31187fa8ddb1c34376417f82fe2d0229acad30a69218616a83310d61209e48988868fbb2a0c430476f89fa209a38ec71d0edd022607b80888f8305443ee46a587b61ac230bc8470c2d1a3639986a48cc3151c34643bd8f8217a41de42d385a61982455c2d711551fa646387e886730fbc19c46e98b661ba2247c927091d19f61f6867c8b1316245a3479b8f36360229fc60f0a7d22de43a886b07910c4e2f38605062522d646688cb041122ce53981ec890b0304371447f890a11fc5ab48b195a62afa457caf3157d02e605c8078915b1b8c5a248ab87d617d21e8cf1106a908664fb83d0842f085c10c83949153054c452c0550afd228e33985f4913f29cc2d288f2913b244c569889b8f761c1244ccb4912262bcc2b7488d9226223244bc0c5040d224e0f6820c91230f0c2a0839c81b302dc06c47e98b661fa23f9c5b30fe515c6570857084ef2d2c13b8b570df211fc2be488d8536221a444c4170afa042c53a857289e3073c278488795a60f9e3dd882c87cb0f941f3820685bb2d0416e82ec910b0f141cf4881818601e243fc0b9017a081a1b5c36b0ca90ca6194887f16ad09ae135831508a205846b445b791022d242a78b4680b7016c2db8b3e90033be425dc8011e1a12ea0dccd7f03723602231c78f08c5220e435884081430dc405048819dde0dd4778487f9d3621fc74e43299d3a3a6c1948b44865b0ca41968b5690ff0cb45a245f98bf20d32013c8c5004d20ce59f8155106521f61d38b4690f720445f5880e89fb13f45a0411988960464129483d8c5617943dc883c89c705140a3820685bb2fd427140f585ba2d12078c6f901e203d421445c59dde171477848799b7e15746e48dde8f5f2cf42d287ae90cf030c17046ff8a361ffc37f45058a0a2cfa0c5c03d0352062a430c877001115665a088550ab107be5a0881b03dd217e5408a830a5521660fa878702f9213630287d507e520fe4918927041120f6493860505050ce619c883b852a0b142fa44e188e6138229ecde50a7a36fc6e4483984862de411d483790aa20da057c207015e15fa41bc9b90b4a19a2374c71d052d042e08586e9167920d63ff8f629067126c14e4831892e10fa415cb47053e20aa33ec1510cf920be3e8882d95e62b12415cb4706ca2dcc1af4827968e209c1508b4a904f2d1c1dc8364904b21ac4054823908e17c4333444f95a60bb2052cb471362113a050c0a1014a2d5a406c9bb13620d72404c2750539042e0858b4a900f0eac19b86e28d8723ec36181f30419123e31a86b688db152c05b8530838f11b424741bf9afe36040df81c70415120e3538482900b0ec41508b4a8f17027c10543e390da0f8a02dc05b16890abe1578b448e1f0dec38746fb8122022c1e046f1967e045c0d2819c8ca7270c4e68b588b1b2d1c56986fa893b2d1c378858c85030a9c6b58b3f167a355c0b082811ae636221b5c78b0ca50d3624e878b06990d661b5835889771e2c25d460f854e183a28fc74f0a3d0b06153874f032e0b0474843178e9e0c5a1a0c74f068119063a7864086130a9c1844803854e0a02029c197054e014a056c2a701590d4e0cb874f054e0d4c76f45dd832e0a9c3a785dc8bab0a9c0cb85d4899b0a9c0cb84cc85ff065c153874f05fe3ada290c197054e1482288c2a7032e144218ac2a7032e0c52135c2a7032e09aa17ec2a7032e0bf20d6c2a7032e06b21a3c2a7032e0d1c6e5461985261862306c36b0c1900be1b5802e8a370dac28d4657893a195a32ac49d0ca90d563c5835486af1e2c78b8356900312747a747ff893a3d423fec9cd0ae10a8e44e82a3168d1fee42387e08ff3053c0a982068fef090c5c282448fe7188439a827a8fbf2d1c10487df111e10823f4c6210e6a1a123f2c15b02ba081a044c0f90b6202223f1c31d07aa2d5a3f0c86d0e6621022c4c58d17f616223efc91f124208223eec497023a0a72166c2cd05a2081a3edc7d115e62ae23ecc14505dd1f5e5a383ab09311abe67d86af19f11f3665d862719791f262a5833a8f8b05543dfc26504851ef659e85990f5f21542b947ad84ce02a412047ab832e0a9c1358451062a15a46b5431d86360c745ab407b80f62d222cac5ad0b2a09ea3d4cb3f04ca04840cf47a39d0e2d147548eab0f430c847478e731cf51e6e6bf81610f5a2cf23c4cea51d4e0c8473985da8eab20345fa880a8e1b1ef45a0461594e61c32149c2a70c2a1d546b485a90f120a4a3aac309052516a60b08d54893b3d144fc8f46854f2d2c68d8d1d093a0a9c5a0449d82162cf21b5c49d1689065e0cb85a906d51d3e3a78755168d1e2e78d89cf1e311e2614080ac8d7f1afc5a346018c6a18041414785815209b43b1477f8e3e2cf23bcc1490ee7) (ReplayFast.packedGroup 6 0x28761d5837b0dc5286e4ec89ee943317f42d54a178a8e075c372838b0a7521de43b85e688a311442a94a15858e11c2468c33311a126fe48f894680632c5446189d90061061e2a38186869b146c1ac834c933326d4312899893431bac4074187839e26220c2c18716d60612140c2811375238e47189ba87033a9c4df41c1967a09340a289a081a315746ef40cf81a2033c5ab417f96820e043e381c102fd216e1d3839a8ffb2c1c537885b0ff9284e18c82f2859b0b342e9457d890613d43364461917e25c43c28cd0882f12d423040bd969615f45c58416805b02f401644ef890e13bc1d982550ab528460218489075e0b341794a0f8aa2151c55d8ad2941b087406d4a0b89c608f2453cdd51bae20821e6c3cd114d28266ab8b3d167e35ac0b087b88b0f04a42c34a07816e0bba502ce8f13e1060659e8043030103ce07980f0940727d422d85d10535280613c856693ff37dc17549fd9b1226ea4fdc145023d27ce2f4860093e33a944df47b98a321142300c7b90c01241e2288db48caf11442aa45659d363a7432b890716b112be2b284ae8f1315542ec451f9dc6144675289bf1d990c9674d83251d390b963c489be85a737cc17240a78a22147a028c051014e0b4a4f7c9b1118626aa4f6c209077b180c1de45dd8bba0bfc2ef89eb864239ca4f4c5db0bbd279e44789e58f6e1ee410449e392fa16224f0cdd51042375a045c23b011608f20bfc17f04190f8e58b83e293bf167c35485cc8cf71f4433d49dd8fa615ee37b857a91cf2cf42d28a7309591f3e3e788e693a321d441c478f967a1e3c2cf84c69397273c4da839491cf181447349c5939e26d41cb434d805e15941a647899d0e2d1473e8e8f0f11179e4ed83048ba3179c2e849c190ba090a351c5b10419022624180890b622f7c3514999916a245e4ec89aa8267049c09985c68fff085410647cd938e1f7a3e3c7c70f961f7a3a7c81d10361afa38ac24904be090a335c7b90ba1182e124850b84be08fa1a6c22f095e1c52153c60b095d09ae4cc87cd04d5065e33587cd13321ffc1a6874f032e0a9c2858f088f5726643e687aa8bbf19ac2ef42c193321f343ff82c08c9319ac32444bd8cd612f2029c7cd00a50d4e33587cd13321ffc1a945dd8f9a26642ee45d58f9a26642ea44cd8f9a266426645218f9a1482288c7cd1332144218ac7cd13320c520d6c7cd035911464cc8450868f26643e683468c33266430c429393320a4c6d28dbc845f245c11744af922e12ba4dfc66b1d7526f64cc8da0937726646cf49b78cd63af20bdc38102f526b61e280c107251bae40d86ea805b00ec01649a9820e160a4d3c03b017d0446088858285ff266433587cd1d0e0bfa4d2c767048d268e4cc87cd0a4211442d483148d8f16b436345d78aaa175c17249a1967a010c59e8107030312240c0499f8b46083248bcfd311723f52335ceb10cd63ac45a489171d6519ae5a383371d6515ae6e7853c851319ac5e8866e826b0a2409a8c0111f105ee3f6856b0cce04b40bd47378e6e050c59f49999b2a1c346cb4997816e0ebc1ca49039d36240c74e42fd8f9a22fc4ca8cd105f926561d789748dff3bf437f4993906a3dda1c7c38f03c500fe1dc803e8bb3176428f498b96960a84279857c807f00fc17944138542104a4c4c26701821b324c3c54b0f8902ae1e280ab072d25d61e280ab073521f64698925122621f41cd4973968a126c16c830a92e31f3417e496f91763a4a37fc3d10dfd25b646088c704110bf635782fc883f12d420f8607169125ae5a389b103c51c76462871c92d30e745c2839a92cf0efc1d2839692cb0b946ef8df292c3136c268823c92a7254c55c495b96960424225841291b7157c46d4959820e1052033c35d00ce0d92210cb470be2108208fc11f02010b963ff82e48a3f1ffc28f42eb8ffe0baa31fc7ff0c7d0ab63ff82ac8bbb1ffc2ee42ff8ffe0bfa4abcaf30f762ae2210cb4715a610824a9cbf71585254631289b9135525361f0847508d5031e4d480c7072915fe132823a817f02fc028857e905b2494416494b80b616cc14e494994ea11dc0f685a51679251e56989131579251674a87a2926f188c42388408f3b378c29e855d0f3924ce0bc893712661b0a3e2c7c516f212da28acd7f0f62360206dce9b1d3a036c28a45bb8b762f4c2ba410b82162d024a1c0f901fa1afa49dcb1b07c71f0c1f1407580ea110203bc0770af924d642e8875048524b600b80110715248e5328a8114c1247e3e387cb0411246e74d815f1d3924665a284a112230164185490d82461bdc59f84a1086d242e4698ab8920b2cfc132815507e91af635e85a10cc91ffe700885d1bfd02b63ff80ad11fa35ca056c0ad1b1923f66bf8d811ad62e7c6b448f18c5a1a12477cb410f862b4c2f8810b108e0bb21b1c3251689026609186f71065025e04b809906c5026e04f809b06c50f4e28683d291db18cc31b820891d72d1402c83c5061523a60d581a716ad239e2f382828b1f2d242b18c050b1d0f9617383e50b0523967c58ee71eee3bf41e8883491c7355c29f8b3d1b12362c0b08d690a31238605b824d09ab135411f48df878a1db425f48d1858e234246dc1c10419236643a8265102119ee58b886b0c4619ea46acb1704fa21ac311884088f7260c23d48d3925a2d22467c0e5119d16d62da830a91a3)) (q (ReplayFast.packedGroup 6 0x1d7407084f50b361a143f48b3d0c7e0fcc59f805b120a1d24364870d10ba172c44b8b3f0d0a016c3e0821f0cfa042c3de8b4088b3083435c872d052905a64b48459139e0e9c5a288c71f26166c1f687e9167e125c1fa8a7511e60a8c0aa88ab112e04743f9805b0226252c0ce821f0cfa042c0b487bd16811fce7c987e9167e231c2a588cf167a24745a5472d90d60fca24ac72d03e223da1f9cb3f02aa016c2a588750cf21f0444b823f093e28aa14ac8611695057e023846f11ce057a13ccf930a96083c3e4829501861f944a68b4a80132d1400489291f26152c49582f704f22cf459f891d1695002625a892901c2244c5a388d3124a3e4c2a5875d09ea30240048f930a961fa459f891d169500260048b40852b0a544554009967a16647c984950c0e2d1c3dd885516961a941eb88c70fe616544678a91167e016c43a8b9907e623641fa869f0012048c40f86eb14ea1ab40ce8949098e27340194a919f262cf42cc8b4b07ae12542a587f3119e2cfc02d83f5120a20cc3e08a750246225c3de8527101e127c3f686790cd90fce43a826507e501360cf804d05392a3e3b88a8d972a06624bac3ab12e927264e488e29517081c3fc805503450a4615582908fc32c5c3f047838e521e0a544c0ed01ee057a2e6c5cd0cde19a414789cf06b926364fe856911c51ee66b48b3f167a35542b487b880eb01d421b4985930a26345ac4a87816e269a542c9b90e05065e2fc81970a9e3b12536ca6d0415034606882d2889f3bec25d4061889e2d02015c061005525664ac8b4a92232d141e28910920321ac3aa438f8a560e3a47fc3bb04b10a9648088ff0549199e42e824d0ccd0176126805c87ef081c1fb8a4c94c31edc2bd4a4d8ff22292521cb3f027a29824e4c60f167e35ac6b98a4c934b36cc6e7879c90f31e4c0d88b3e8a7b08243988682868f03d446184be85c3189c1c941e3896a27641cc40d192e2183c6b989fd1b6a0d1c0688b40828321ac3a4403793920eac0f1400f967a2cfc0a08d57100602b40b08d6b1ae627f46dc8b411b5236cc6e7853d05d6184443c8a09134a06b4006800f006e0b846724185830a2cf2170c20705c202fa438c32b04510ae65a489d910e106fe6bf8d81037e2cf42b48b3f0572290a018c9b9124a00c20dbc1b7098d29fe0d4804f09bd29f644b87670afd0966243825894f714e42a08b5694f30ccc4854a6f88ee1de2480c72712020a92536c42905521102535c9c70b4a1992534c5a5098d245e487891680ef01dc20a4a678246149a531c1e90dd51dc643a8770943f21ac50f41f5897a192a0bec1f502f92986474819e94bf063c28a820c8dcf097c3734a5d895a057c47a4a5b95a61312462c97b118929561578440915f1f444574831824220c21fac15514a905460a8820700aa0fd252ac54b08d5290e0d8820a918b25dc1c385a3148522c63e188b08a3f12ec28f8ef88623231418849ed855e10f22dcc4b5078a2162171cf6b089a0b8a2d3c4c5070e169a202c40508810e1645085b882b30e144f6415182b205423b8c1230ee20a72529c7a70a5502c605880cd0965293614585a913f9291608b81a2948700d42634a3d87860e5a34cc05b00b21a62145c53f13fa0a2c45a4a39855e158a51bc1170896094a0a8c151040d28ce2d28a7312da23ca308cda91b6618445a048239bbe0baa316c62d104528c63038810945f2c5c4464a2b90ba19a2514c01b0032007404147639d5219222eac5d90aba2d022b2cb410baa15742ec4329816e1d8a176c85d0be20bb2003c565000e0ca2298c0a90a61289606d82151235288e1d286f8940b084c44b49d79b6621e2438c6070add1a8e2e081e90d450c865a28e87064228123cfc3870f3e14aa182c9d715ee21c418243e5818a0f9444b45f585aa17d2257ca5f091a1cd414d44219b7e12ba178c9c7084108be11782f09443230c58f8a5891f3049447c49e385ce281a3c0cf6b005d17be2f789e283c71e0436181e2811303dc0444a0d82922382505c8bd1d250d5677d835493e7283448d496b8dea206c4b541c3838608324dbcbe1102918462a980d0868b0d14308496b902a2f84362479790f20b4a3cac7950f2e2d62411c9c70b36208a49bc5ef0bfe16aa442c2c71109232e0d685188f7f3aa44dd4359867a0cfc44b8a0a805f3d847b98f8d0a3600bc1a283590c211e2609e87be8c131ed449b44af968236a42ae878886b312bc1ac8f871f1211347aa8608909739cc3f3482d9dd23bf22f3caf70bcd1f9e29183811d0e176a3e7c9b112d6169e5ed85a68c5318a43e7467b962a232c41645f5867a17d20bdcb470fce05ea1f2c01700260f9231fc84b0cf50d0631f8340855b0ab41a046418c7e19021a7c2ad0c8108be117834e868b08bc1a24649936e19224dec9b71da526ee4db8ed086130c244de40ad815a26f2175cdf905d522d66c589ba911302f444447c797ee1f1a3a2c8b50e8910ae48f842a928703fc4a140c78aa2031a4a4c475129124ee31d893a919f037c46748878022221a48ec3d7028211dc36e41dd8e1a0772335c91d13e513be29984ee826b1794335412d825a04d2430c3db10c11f063e08b3e857f0abc15f402d828e00b237fcee70dfd269e19983ab0dc520963038824827f0b4409f89a6943f1ed442040f99db23b8a044c0f9011118ae315862f0411) (q (ReplayFast.packedGroup 6 0x2d1a2e1cb4709f20dc41ad40a1967e06a4050423990c2225a10cc10708cd05ee3e888248223044405b8239046218f410c8b41108e17c43e185c300c214344558b491226271c0bd42358d4e25f450c4219968208645a48af30f6a211c11a8231077a209409189a9112e00043434219816e08622f1c3cf14a5086659e85e31681044608883ed1681044605b88ef162e08c459f8467112e00045a48913168218b4088415990c60ad2088c21902b10416082811084f7233413d41bb9ad62cfc66886af134506be0d781bb09fd1b7e36f857a8d3f27dc34f4051835a25c4672805119a1235608586db030123165a583d90df2106a455c3330cc51ad635a88550be22f8c5354883967a267c2bc48699226201c5a34867920227443aa44718dd60e1c49b820c862b03d44618471168902ce05980390629204e59f819f16e206823ffc18f0ffe06fa3fec7d111051fce1638a3c8f9f1ca438f814b0afe2cfa3e4c1cf0f632d046d489d68ab709442ad47ab828e23822bccb3d0e3e118c2bc45c396822b4c2f885c28ebb21d4434823e8baf36fc2ae85d6810b01f404280788407080c0cd472d859e0fd237ec2cf132d12e627e84b915810a1e14f828706b50bbe27182ee895b217412684ac8df71a4440746dd8c0e040a36acb4b07b2066e5a5820b0852066a365c4f316951b1e0918121101517de58b829b0f05178e31186b487e70fcc47d42838bc617dc141426b8f5609ac59e46b990ba211c11e4309861235fc05688031aae35545ce8d808a2f2d245798516806f0ebc01b438f871e2d1a29ec8c5167905ee3f7817a804f009c29e415182a22cfa2d3c5a7168d1a7e48789988d0f1f4446a445981ce116218ac0111499034618a80d08d0b1b2c59e4359977a0d6233ec90f14350fb63e183ec813703ac04d427981be09e233aca7f167d17be2f78b4685e30bc45a3460990d61822162cac118122aea148c2c50521095612a88fe8cd326dc40940b585b602d22facacd0ff9179e43985e687df0fbc2fa4629922a18a21dec915077913de4e784f682db05b4777455f931a2722145c28b11c5129e00e8019037d127e011801f037d125659f813d0f51104e27e8ad30a5a2d1c5e08412830b19c40c244938f9e2d1a237c2d505b61d9c16a876d09c6047a22dca730e3e123220cc54f1d8a178210ec21d0ad908964c089d504490fb658b87fa86c711045c9843c8677152c506429787be0f1a04dcb3d05ee29cc04d427d8f62131a0f3c3a9074223a20dec3a907421be20cdc29f017905b677885b70df903c60aa854b07da1b72004c0091f2603c20afc20912da13d42cd81ed090619a2079ca8b02da2932078cb4b052a2d12077c27d1681028602783c081332cfc136819a805703c407980ef08510026494892b00120abc4898b47124a234c7c98b4b0056026410984950f9102667c982cf0412083c0de833b0fd22d1459f80c302aa126c4a6402b80561eec5a0402b92522cf449582f714e600ac20c8b40805724a44958b3d005621d42d28a730012258c4af820912da011c050815f124a234c7c98099168906f62a58f9282bf13d434f40a190ea1fa42418b3f04ca1d22023c1e503ce23da015c02b051e2d2c494892b0012244c5a3892511a6011c4b682091f26152c59e82f7055e1fa414b8b4500b60b643ae80a10f821252050c49f0dae2d02023cb3d14e624a449582f708322d02015cb3d14e624a449582f70012258c4af89251226234c22d802b08322d02015cb4b167a169453982f7055e3e4c104896d041e1a1402d802b1f2602645a2402b8c7e1fa42ca8b45167e0b640aa8973094e0f0c0238f930a962cfc24d82d9167a169453982f7055e2d1c4e7849f0932030c1f0867507ea225c239802b10ea057c0de846e8057027459f8155093620cc249806d00561fdc37d80a0808f23d41b1855f167a21d40238a5d10aa2d022afc833092600ac10a8a5d10aa2d0224ac8670186031444b83e10ce911be023846f0d92083222dcb3d14e624a449582f709ea2d0420ccb3d01371b6c3d740998a96026a004c099167e0024221892b053624a422d86f71f2610640a48b3d07962d0220cc0090886026459f8b4112560a6c494845b1f262d2c1eb86f707962cf423b854b0d0e11ac16c8b44852b0f5c2a582d914dd026e16c89ac81333e4c04c82d91689025e04d8097087906465a383ab00fe0d720b2c165083102667c9892b0012110c494854b0132064414d845b0dee0f2c5a04191967a24745a5409992262d1c00484430426026444b8b4b10c22d1204cc913168e24947c9854b12560024221892908b612fc04c887504ca149c0c8818d052a3e4c2a5891d16950a5659e83ff10aa2d0204ccf930a9612d40aa845b052a188c4358b450c0e1a6448280990a4d116637986d487e72f4447b42959f2608fc5a0885d1696247459e82f70db60ffa004c9251f26152c4698009052a3e4c16c8b44852b26b45a2427d8bd6157a0dbc1a9036d09e6463827d11e105a61338767047500267c9800905b22d12004c9251f26152c4898b4711a605a449480e112262d1c46989251f26152c3ae84f50c0e302425a8009094629045138a3f168a107c13c859b0d0a1fa4363849508b23e4c48988d3124a24a4004892b0fd20a5459f854b123a2d2a14acb471f2629045138a3f168a0a547c98b470a96) (ReplayFast.packedGroup 6 0x23241f140bf817e1fa42b0829a84cf36a425c421993fe0ab205fc57b0bb602fc6d4857b05a22d2c49d86191bd611846db861b055a27fc2c589a504ce14c46aa880305161f943e28051039a0f8410c8b448bb702ac5a2457b817e15ec2a582d18e3e0b422bdc0bf01520ebc2a585510a8e2d1438f8a73078a0b1c52b82710736231c48f890b16922bca168ca7305a111b62dd89fe85a32c544618a56817f355c40180ad07da37ac2ed80bf00622d2205fc2d111c60fb459e826708da1fa40c3824d015202fc0e582f50ac22d2444e8b470bbe2bcc14d87bb0aa208ac4a985f91696110c5f888d50af517e655c89291401177e3d5870e817f1eec13387e9049a02a412287ad028e051405f829b09522d222edc4bb055a27fc2c58da91b6d15862548b4885a30fb46f58d57100602b42af8db9055a27fc6d489a4817f15845a282fd11a60dec5078b46807300e40a982d1017d175e0d6860e8bab22fc30745bb9b7236d42b542478c1e0a2c3f282471aa9162e6df855d12f908d640e82348abf0a4c6dc861a8a67110c3ed44d39b7237343ce44cd8526133430d40a78536029a266cda91b6d12ee6df82930c3a186c2ae8dab1b6d10864898b4885db0bb411e4101823a0402202c9c70b36199a030c5f100c10f1e26685d4873b16ec59e4381967e21d40918a8e859f0ebc167839686a7151c54342c1873613441cb42b78a660ea41cc408791ee23d4151880c80fb01f40438335039a220213acb3f0942048401d827500b22a320e9c60713b2158a0ddc4050b15065e2d2817682f7058459f4175802600341bd82b6814f082436d86de81430e0474385da80772cfc02c84a10f9100be017803b12562d2201dcb41026a00be01d802f12d900ee50c8b3e805f136c26988c3169200ec0eb8897168203d4017839d139e221c03a86a5169501d65a389130b1900be38681cf09b6134c46180f5135a2d243ea8d6b09b2132c1e3803b03ae225c05b817502c2044467281ad0c1e334435780530abe0b4c6f581bb084239f46d48b410aba36fc4fb80a71aae0b0430c861d015a36dc6e68de313fe0d0445e8643128a1924062821f14462bcc3038ed9134227c44de8ee70ca21c3426c84cb039e2d044fb80a71aae136c26988c301ea26b45a487d51ad6058476c855d19ca36a46df81d71f263c147b582ab094201d4050816d1dfa0f441ab8e870bba3b3c7718ef909760d247bb865f005e17e42f083531d8617b4739417596822cf44b689f7014f0f2c155890c8077136c2698b49118603d45a081d703b20e4c25a817b040e083c0e983c703ae07640bd8207041e0a6c07a8a23114a01540e78dbf1b5218645a0855d0c3a136c26988c3135a33940d6860f015a36dc6e68de3143227244cf83411ad60e4c26c8b4915e6181c76c8f0509961c3401d8161016a39cc66881bb118225b435785d71d0e27443d18e7b1d1e192405383cb02ea048c250819c814f355c4d080a713e2176c4de85df1dce3b3c3288ee31dfe0f441ab8197108e1a1a0cbcdeb0d5e33440b08d6b0aba36fc1a98efb09760d240cb8f931ec23de432f878083a7026c104844303a610ea4d0ce9b1d3a0bec544890d120626820bdc4db09a603d4461839307860efc51184d916922d04265870d14362cf426c81cf09a62bcc30384cb0e1a0aac25084370882048c363817b116e182c12786f91695288e5a081d9099613643868a19167e04f43fc8b3d14370004463829b04120f2c155890c9433073c5a4870d0faa25b21e3cb4909a6073c5a084d90e1a03d44b6809b0faa2cfc1e38b4a8fab21bc37b85268077081c01d83f68ba31f542e84a0d80fe1f5a4f5c2bb16911b4e1b6836711d1118605683091006183c6b484611aa9086616481550431047e3b3811f040d19b6369866c93af2174422824087d31bdc1f44833967e016441947a39d0e1e8a458c913116127467438b450c86191c4f588ba8f4722f474987a2936f2bcc51840ab875e0b1c055440b827a102a48ccb45078a24620a4c14909a91f9659f8d690ad2268a25cc9a513fd045659f813d022911e627e84b908f21d1a3e8c7e50fa126a63fc857e9263273c371428392620a0a22ec0f514ea117426b421d843a05b247dc8fb1ddd1126154844906c5190e3218e871d2514664b885189013048448e47c9967e048440442d39bd61f2416949a39ae627f24cfc7c905d5175e5a08da90c22073c2eb48cd919a233a03cc07f00f126660108023003a2d2c27986d4932f0f64278498d8766288a459c5a51165218e4618b3d14e6218a3a2c2c90fa11b76072886f0e8a276436e498190de181c3aa497d9b9a378a4b9ca7314d1224e36d842690c726e42d288e70d0a224a3ffc5150ffd210e241886282b3210c0ac4115822a06944094963809e06a40d14863908e218a48ccb4505562462088c1111695247648e8b3e92bf181c4ec81e8929b2cfc02c8937967e047448ec4a10539241659e85a50aed1d5e2a787568bdb0dec41d42358bda08d2480c96d14ad23fe09188128efb016c251877d053923ee4c28ef08223030c08880c50d0123c65648ae90e8d14b6244852c90c717ac14447d188ea1dca088c11116891ade4fb829b08861ada31ec239168212a414d423989fa13cc162411182222d0210cc475093611aa088c11104720fb459f823104322cf431f42398472))))) (q (q (q (ReplayFast.packedGroup 6 0x8ea1bfc9070ed6070200bc54507be11aa00acb45002e00543b68918835b06b44fe88b511fa14621adc0c104da08ea1a5cb4112ca157213ec5a304f901c659f805904da01c219dcce50d5e148218ac3ab139e1b5a184c9d3135e26aa17ec6570b52074a17acb3f04da20ca176c97b0f2a1e7a0f9c1f103e623da175c98b00ee1e2a168cdc910450b3e3e68b46830306044fe88b511fa232a165c5d71ae622d43f28d57119505ee0e089071aae15a40bd8d548433091c12d861b0b160862164c2ed1681014e2eb8052855b3aac4dd42939d5626f2145ceab0c910a1e45e8642850722f474a42799176190a135c3091b6d099e1848292815b02b46db425b815a36e2123c0ad0525085e135855283a709ac2aa41c184d636d20d6c9710a7d06264b8860e830306b429f403981f600e2053c91f014d047e271811e82d3005c2f64147850e2d1a0a1c413169504fe0e98b4882771c641f441018c6a0a0a073c95f169102fe492886881670b2c05940af81d61162055c13b0201026e49085d080c3039413c405d81ce026a028c9d9107e26aa01cc4630dc21d42007c03900ba35ac59f800f027e052c3948143075e0cec05b854b07c202bc26a8613035a014405f885d19ca01845a380ab028d050e6f58d6b061212ec15689ff0b1636a46db413f80ba35ac184813f1bd605a409f814282d312ec15689ff0b1636a46db414380720ebc19d854b07c206b46728b49006228545a2413f962e1822007c05d007235ac18482811b72157c09f8b3d08fa2d141648b3f0936152c1fa83eb001d04fe1a08da9134901a658b88c90ff900e63dd805d007204fc0348b170c1104fe02e8039167a2cfc0a1806902d21ce439d8b3d049a2cfc09f8847162e2d2c0e0818111de2d1c1bd82a1042e04d4343829b000206240c88206842f110c5a4416980ba00e46b583090502157c67281ad141216ec1a0861105d501a66b58309050236e42af8deb055a27fc6d489a4807301746b5830900d21ca46f5821700d201743948deb1ad60c2426682ad13fe091c42a8d6b061236a46db89a5017e01845a38b3f0e561c9401c80a9075e02ac0a3855102d2110c5a44169967e1cac39480390152052c5a484a905ee0a6c00081690a8e254c57942478b1636a46db421799ca06b44e4855f1b720ab44ff8da91349051e394814b0f9e13540b482f50662085a05fc73f0e7a35546c08803134502ae0188b4880d318fc02e8b3f00d203d446b88c3168a0ebc05b80ab017e27240d682fd19ca234c1bf826d007201641788331066a15343fc8936817f37ac02e8d6b0612157c6dc82ad13fe36a44d240ab862a02fc05740698c7e01740348b150aa202bc4e481ad19ca02ac5a2406980d229cc24684a30c7e017459f827114ae27dc27a814709522d220a3c2090d06051c5a282c712221a5c157843a828f33940d689c9015d02fe45f89c880d318fc6f5805d00d200c45a4406980d22d12057cdeb1ad60c242af8db9055a27fc6d489a480d3234c6b58309058e0bf44e4855f1b72099c156405d817e33940d6860f015a01746df84bb015e01a405f8ce5035a183c056805d0976051c3dd871b108a091c05b886f0f76152c5a486fd059e2bcc30388d3096a188c42c424785a21f845398b1707d209c447641479bd60ab44ff858b1b5236da057c8e309a60d043d882ea80d302fc67281ad00ba183c05684bb1b5236dc2c5834113fe0bac6f587b11276238a02ec05d00622d2202ec0bf19ca06b425c87bb168a02dc1d7860f015a01a42a381cf0dc6091c496833f0abe02bc12d80b709721eec0348547168a269c5a38ad3169201740a38b17105d096e6f589a9055a1ee423640af8f7601a45a281cf075e118458b87fa80d30a2c25c8b4900d20cec31183e280d301745a284b9113a2d2c2448a73028e096c021871f058e02dc1d78b47066a0cc415084e305e602bc1638043075e12245a382a105e609342a8823912b60c64040806901b102be4708397162e0f8c1808271015e23b2145cb4908f201745a284b9028e02dc1d784d1017e33940d6860f015a35541458db90abe01745a284b9066a0cc41a5835b1bd60ab44ff8da913491346371855112a62bca23ccb4711390d6e5398845162e0f8c3c1863311ba224c4b6434b858e152c5a583d70fa102be10980ae80d301a41ad425b80860b1c05b83af0dc615445078abb168e13f4402876f169602041a5848912b6284a0a3ca730e3e0b1c05b83af11a61b8c4b48b490a96151c2a8892b122624a46048a570ace2d1c46e88c712da2d2c48f847904261b6c1e586a5054206443ac820704b6051c3858301142112e605f8ce5035a183c05688e30abe36e425c87c3162e1fea25ccdeb055a27fc6d489a488c3093405b846109a21f641ac44618a8e1b8a0a4c24d02910f866f5860f015a3554145855f1b720ab44ff8da9134901765a28c0f017e33940d6860f015a118405f8ce5035a183c05682d11bd6017413287e50abe36e415689ff1b52269202ec0bf05a237ac1f089f919ca06b430780ad00ba1f942af8db9055a27fc6d489a488c3238c2af8461068227fc6f587c30ff5118667281ad0c1e02b44718db91b52269202ec24d016e017409e80b51692091444e81cb0ece17b45a343e1817e33940d6860f015a2cf46aa828b0abe36e41688deb055a27fc6d489a485a3) (ReplayFast.packedGroup 6 0x2d140a781530716035c371403796922d1405b8547017e015c5a28037016e1a742508b4b09b60f6405b85470dca259c371853b076612d41e186f90996295421d4037968a2d2405b8547017e2d245a2805706a62d1c09e8153012e055459e8a73016e151c0eb838b126207643fc83ef05461b8c50b84b50ce6055c303870d005e123438388990016149401b81f912f625dc43983b50b91025e37281d7016e151c04b838c8aef115c4074571933a14020bcc20d02f2236a094c1290e2215da295ca6311b1064e4f2820903262052291c9270c010db64d988570ae104c6098852286cf0d9c1b68b5687f30dac1fc439d967a0e7453b852a830b061459e456189421bc204fcb4716960a7c04f405780ae2d2401841c38f862bcc43586070fb622bc40889f513ee1fc43f581c30e761ada1dcc671148a082a18fc097168e0c7c2b0435d968e0ee41ae883b00fe1fe206ec0dd0bd9155676c85e8862f193441683170bbd151602284c68a7b16a44d142d785ae1ac226fc1810b52014a1b7c43d022e0dba24ccb4701020dd424c436f84160dbc41544358cba15521cecb3d0a7a1b842f1839c86933d7c1a484df086a0d942a24537932614da1fcc7230bbd0d1637f82a6855b0a9c1a2401b8f7e0ab400d83f88bdb038410645e988ea3b8c1b583eb0bbf19641e88365132608bc29bcf8b0a6d174632585ad8e46157e1b583d10ab719644c9855586ca3e2c2a2c3450a6f146c1534513967a15b4093854486930d2432d4507906a196a26fc8351ef1125e7748efe88eb3b9c32743eb9dce3bfa123c2470c39099e133861c8783091c30d43bb8c32186a1b2cfbf0c190a9e7df82a685db273c2a8899b073101463128050859b137c1e0427d801a0b3211bc97705d9085e5e883ea807303fc01c416983021552070c27d167901c60388b3e81bf037c07086dc802300440b441c187ae1d12080c5370775036e030821681671f2c0804097801a02ca034c55f168901860d681c080af025c58b87c316922d14034804f07da12a406d847502aa2cf402e806100ad01a60348b171692156c1f68b17012e09945a281210f862d2c5a48b47075621840888645046e204c24b811500c212a414d81ab034e04842508b4b10c218f408f833500fa1b541058429058a0aa414f843915a6144c28381e70dc60d941b38a7a892f2cf431f42378ff208dc19a86e286c70d8c21f43b1968e27e43408239066a0642113c9731679025e5a4806915e61f0c303886b1022025c44e8b4715e62c5c3e1833714f2125c45788c90e761fac3fe409790422094091889d168e0eac58b8b4b168a04443718227046e08cc04b863f1679025e5a3886109420eac05a813912c602ac103807f00f21f5c032820b053e025c1d889f90589125e44e8b4715e62c5c3e1833714f222bc46487f10d6d0ef61eb849708250ac653982b080d30ef40348661167901a62e88b4900d1165e3c984c6877b151c05b8b4b0bbe2d1405a83bd05a20e2a1dec9a70ba22d2449887b502820ef458b8a2f104e12e431b85ad0b2e231c34745df8ba22cf45a480698e52211458b8069104d15ee250857a830b0a7c0c245d1968a0d4c5a3407380e604e204fc09f1055014e02989fc8977122425d456581da27c20e1c8ed143d049e2b687a5024d04be1ce812f03850d8e45c8a3906c5156e57988b0878306741e0812310ea1d522a9c6050ac5148e09b857689f70b1c42d42d183ae02aa087cdbf0aba0b42030c84700c221ac0874475894204f433a43bb88e613ec1dd855a882711d439643fb90922d621fcc5530f2d0a5e31180fb052d06161fd83f903090a4e209829289e336fc17286af0ac9012e02584aa82b3208409c40fd8a8e13c206dc2651011008e3e181588043008c01080da81db03b407b891a803703f407f891a8033006400d80da864b2d1c1c385d0825704ac47c41139ce6212c2918292821f044c0878840814327c40508903064a1ffc2b245db907e039a2e8c5e9122a162223fc47f045113c61ec84f08b9f2b4c489894e8b77016c091877503390bce228834a85d726e4498429781fa210a03bca77098d019e16c8543052d01065a58b4709e6122415083a70a42019c163807706320bac02082f2813f027c05e44f1866613cc278459f85460a841f944b9968e244c25c40519372230c0284533853614ca2bdca3714d9049e093856c80cf0a8427980668ac30fd45a383b900fe0dfa2afca0b0559116673d84588aab1abc0e045538ffe241a093c7a711f5049609381248a9b1a546724459850611622a2c6e1073914fe5068206824b04943374521968e0a84279836486ff2d1c15084f306b90b2e6b48b3f059614841bf45318596118e6b48b3f19ca3344357852108c5134e19983a711090ab63df87a1055913462d18720898b243c26244cd8a12140c5ab44bb85420bca25cca5b168d11f62c58dab134911e62a3835a88db21d4435823a81df2704077446b88722f1421e4071894201c2054c0a90f310e06408887b0702203a231cce50b9e0dfa06dc0db16890a2e209828a86c32d1c47481e706d20d82230c1ad0fca355a165cd690595116615684139d0e3a3a186c27f176e0c3202bc96d0bed012602b804903310fd6059820687d72d045a385f115a616842cd817e859f166c16743e98b3e10c21f1c2d909360fd21f0c87510da)) (q (ReplayFast.packedGroup 6 0x2cf45a38065075602dc00d8b4500220b1c25083f50826084c08e80930aa2254c4958929088629cc17b88c714ad024e2508b49006e015c40387f312ce0e5c44d84b509fa10ec157843d088a111c3a5823f04be09da047cb15124a254a03ccb490c0e1eec57988d910ea226c29587ef0fd604a2032c2a1169501261b58ecd0cb227c41b2801901da08bc10e8344807f2d2457985528037006c0188b4880571cc433e40218c960fe200ec22f07a214da00dcb4b003600dc5a4889d168a03d40a9814f168e0dec35287f9042201744b6401b969600dc5a4889d003a2cf4539815702aa123425180b702a62e640a78b4706f60eac5a286e30a8214e42a8822b04361d3443087f9042201e403f829b0fae019400d8121005607ea00dcb4700ae053c0a9837b075602dc5a286e30a8214e41158037167a21843fc807900fe1f5c032803f050a29cc2a8874d04220a6c0aa81571eae11347b5848d16923e4c6f587bb15e6006c6b587770ef6202a00dce731aaa200c2ae8dbf048e0d3c5a48af30f763a1c5a28ec5167a268c12d858b13fe27444b784bd00921efc01089f300361b44465854d119d01266aa880313463b147398ed916923c1423a85e906d63b3432c8365045e0a9c28d8f8b13260f443918ef1131e27cc4f88e8f1cf61e5c6d48db2805715ec21f802b0dd2012406c403f9afe36040dc81bf036a0d9a00ecb4b006e2d2444e8037167a29cc0ab8155091a128c05b8153029e2d1c1bd82a1025a15041158b4509f60b1c1ae829112ea0efc27c87f900f201fc3eb8065003a07ec09082a1023215ec21f831907fa00fa00ec065167a023c049809506f2147428b857b000600741bb885511ce27aa096c14f02a62d1c1bd83af016e1b8c5a2410396160db206bc0db12c9035608b81b1033d02be29e81ac812f3e4c28d40378a8e00da043c86510e62d6203dc213023a1df4013403796962d245798057010e02dc2e5825100f6281c59e883904be09bc136826510ea2d243038037012e243c4ec8b450942219c2c782b902460abc4bf846b088e11144c6802b0df20efc3f183d5065a230c53989b10db214940f5810313cd01ee5a58097006e2d2448789d9168a12841ec807b07a60abc21d407b96922bcc0a781530716015c04380b70b96092c1288b99027a2cf44eb80971692181c01b89d90b1e0abc48780e7057201ec0ab866b168a12844618a7301ba02bc15883870b921b8425687b70aea167410483cf036607543aa874d10e62c2c1ce40af87b20ebc163839f07860efc37c84410a06133418e847e812f2d2401b892500ae02dc043809706b620e422985cb049a2cf401b88c314e602bc02b8087016e172c5a28097107209bc5a4824b04a22d1c199803709420b1c3a083bf01aa0fc408e8af3027e0abc21e86f9169503565a38339063e2d2a057cb4915e61eec0c940979692181c02b8087016e172c1268b3d168e0eac199803713b22d14250815502ae29cc5a5814d09e62bcc3dd80030722039c04b88c30e0d025e42e876102f1021e02b80af049a035401b80d7010e26c45a4890f168a025c46186070e1a276405b80b5065222dc4f183ef054604b42958af2825b1bbc388812b025a161a0f5c8751692181c2c7807b0a561e1c377850083770aac0dd40af806e1c3406b88c3010e2cf45398b49015e2bcc02b8b450dca02dc5a48037012e035c04381cf0cd62cf4539890f1186181c38689d90942163c03d82b9055e23ac0c983c910ba1724499838711460bdc15840af93622d2448789d9015d021e5a38333169200dc4928097010e09345a581ef16922bcc01b892501ae015c539808701aa00dc46181cf0e1a07aa0f7ca29168e2d1401b84a1075605320f5c05703260ca2002c1eb0b221d4c0f980470009021e5a38333168e2d2c5a2803716922bcc0f7808700aa21841734087969200dc043892483df2cf45398b49039e181c386871d10de076c4c086d10dee176c441408796962d1c2798b4915e6035c5a28b3d14e600dc46186070e1a27642508087006e2d2c0e78b4716922bcc0738b45012e181c38684a104da2474091880f07561bac001814c810f07bc43a852b0006168c377814d16e6021a0f7c0371696073c5a38b4915e6039c5a280970c0e1c34250891d0246203c3758003075605320c9c8751692181c4ec813f0a5621643c386d10dde15c20a6cb4716920f642798af3027e0ae4157849908520dba06bc1d7168a07641fa8b4b067a0a42057caf3057201ec49e8939127e07bc361409783b21fe40008153027a2cf45a481cf0c0e075c3868037168a1b941c583ef05462d2c14886a5168e230c539890f0cd626c438b8493062223cc29285a712f6082440d85c90dc202bc379884f10ae1d0c0c9880f0b0221cc54b81ff071d00de5a48b4500ae0d4c5a3854f1db23b0c6f58da90a8e02dc01b85cb049a355440180ad012e114c2c589ff1d0e0d6c67281811b661e5c034872307760d044e884bd0c963c141e883570c0e20e413788750496094442e8f6b01ae2d2c7ab83d9089a264c2838f8b029a0f6419e833f016e151c16383f512ce047437c8253099105367398e7b1d1e05347c982d9038e259c26686f915e6094c0918866829b2d242a78ed9069a0b8c3dd8af315a61d247af814d1236147a06bc0b70a8e035c371409780ae151c05b80370b96) (q (ReplayFast.packedGroup 6 0x2d22007c0370f762d1c007807913f22d24579890b017501e601b80791692227203cc057006e154458a80b7168e2d141d586e306620cd43fc8807001e2cf45a583dd0d0229cc46f876d114a0e5c25a807901a608fa007c00f169501ee59e8855044d0196579808c802319344f8836b002100762ae8dbf1ce636cc3cb8e7b08b2193432b85d910963b3441683d106ae19641b2822f054e146c7c589931ead006e579808e802319647668365105a0072007c037001e2d2444e400f8022003c5a284a108922d245a3886109522cf4539812100ae09944fb89f5181e02dc00d829b05ee25b4107859d0ece261c1228a5910ba15cc263810b0eca035408d804d040e009e03e820a804b2bbc3ee400f806e2d2444e8b4715e600447ab8f6b13ee27d46078057016e006c59e8025001a004c108833500fe0a6c17b896d0fae2d14007854b07c60b6405f80c9143a1d041e183bf05720dcc270400f967a29cc2528037169222747628af30f76113402b80b71aaa37ac7c98a59011a35ac0138925017e3c1403d80570a823c145a4803715e62cf45398a59011a35ac7c9889d168e0cd403f87d71d8a15746df80b71db235544018deb001e019416384fb032236a44ca83bf015a33942c58181119627fc6d98797050e12f474380690bd23b3417285d90cae21541138d7f037206d4067407b9ce6181c03d826d00b20a7436386890d2a1a0a03dcce50302232c6d48d55100636fc2ae8247069e2cf4056858b13fe09e425e80e0804f2d2401b8af3167a29cc2ce889d168e01fc19a8013001a1eec33b889b03222b24566853505460cbc47b81f703fa181c04384650da220443f787eb025d009659e8a73006e2d2444e8b4715e61eec00880b700362d1425080cb00f6152c08082d91492292c05f889b004e043401280a9023a02540c980e7091e02cc076819e81532d245a38861094204b2012c057003602dc0648037169202fc250889d168e0eac012811d0145009e02b801b016e01ec2a580c9006e2d145a480bf0022292c52482d9113a2d1c08080cb10c2128459e8a7307562bcc3dd89f713ea0a6c107859d040e0474051802704da016417a80a9034621742cb4027804e064c4a540ed8fea037203dc0cb1ce600dc0088b49113a2d1c5a28861167a29cc7628af3089a3d5c7b589f713ea303c00d80571bd63e4c03d89251256110c78282f712da083c52c8207011a36a4076407b9b5200dc5a480cb1ce6004444e8b47168a2184226801b00ae37ac03d8b49095101ee7c98b3d14e62d2444e8ec515e63d5c7b589f713ea303c14d82f712da083c52c8207011a0254076807b1e0904b63028af30f76081c02a85230fe220443b8880e821b181457987bb167a1c7c43d87ef0fd615d43ad875f109903b66aa88031b7e1574123834f015a162c4ff8279097a2cf46b5809519ca060446580e18aba36fc76c8b491b661e5c73d845908ea17a41b58ecd0cb21f9c1b285d9045e195c15384a70a2a146c10e88e4819700dc0088b49113a2d1c5a2886109422cf453989f713ea303c05b801b07ea104c08e80cb124a24ac221880705ee25b452c88cf0f7a1df408582210b05032e01b8b4900221284209801b1136032c59e8a7313ee27d4607829b05ee25b452c811d16922bcc3dd8b3d0c0e233c3de877d0fde236203dc9f5167a0bdc5398b4900f6276403c40cb969212a204ac26d129900465a480370196025400883350175032e5a3889c81770eac59e80b7169200dc5798953124a2d14371854b00ba033204ac0110026003405b8b49006e154458a889d168e28745a240938ada000c77785b7068611a2008cb49006e004444e404594e625b426b4011969200dc0088b15124a254c5794011967a29cc5a380571692006c01b8045167a00445398e73168e0eac02b80b7003615445878b07168a218425088070126009404a811d02020b6406480a2812b3e4c5a38057168a3a1c01b86131e0a2cf45398ec5089a3dac76c8b491aaa200c6f58dbf0aba2bcc123834f1eae009408e8da9015a162c4ff89d112de12f404a887504da1b4467287490302246c6d987bf0f2e11d473d836b1d1e10d44f880ba812b015c05b880709420eac00d823f04a2092c05180f5006e3d5c7c984a11e0a2cf4539844d1ed63b6400d80950e3e013414e830305f210f474d844b0f7e17142e8409580ae02dc11f885d169200dc5798f9309423c1476c848d011a0a740cf82f901c23a6c2898094808b032c5a288610126152c0228213019a254c57940cd925624a44b68614808b12840908265167a29cc05b8a8b0eda081c4528645008a1c7c3c9870881972cf453980b7169200dc3dd8af3058a254c495892905ee2d1443088070a96185407a896d04260f2c3ea8607040e048c02a891d021a1fac46c40c98496142a049c4a1016e2cf413281210afe1354076809315161d9c42e876d0e3e1e4c2a288a48177264c76683d11dc60faa051c39712ce12d41e1843b0df227b204ac7bf0ba102363bb8980804b00dc5a48b4700ae02dc403889b09fa2bcc25083ab00361db450e88df072e259c01288a5096a0f0c303843b00f215bc1578839047e0774128824b0192032c0f081df0df2051c04a84dd088210f40468517019a045c05d80a2825307a444140ed839615fa049c645143900465a4803715e6023c5a4803715e6) (ReplayFast.packedGroup 6 0x2ac44b4111969204420a0c107118904465a08609168e05045a08b47066604420a0c0fd1695044639d873908861f0c4238623028212a414b868712da0a6c2a3811105d61c0c106888b070903e607c849683033b6423a404f967e06a4027819c82f31abc6728cd11b66137c298411b82362d220accd55167a39cc2ee89e9093e063c512415199a2339404082fc80e73d5c5a5844d123601ca0a6c86102a100fe7ab803f1695045e1638116828f0dec27d40db9aaa334435780db167a25946f5863e825f031444b838b0521045e4308175040d036608b80d8825b0b642a584be8237249457982b8821b04f41638055018a174a080c6c1041902a6312867c803302a42b2801881db0a6444b40e193be083206cc8790331035605683c081a708dc2e340cf839210ea065cf6b1eae2d2c7678ee3092e0f444c98f8b069a0b8c7af88010832113a064c2a3051e25041af40b581820f1425f40b19cfa0a0c14580a90642212a054c29308ea157c01e87570e45028e1df839680ef122c03b8b58813f1f4c3ea409d8182134a041c71f10a61e34113405f99a2339402f408199a20cea03fc73314ca2a0451040738f7e16b2032c3b7062d017e35782fe80af195c3b581d280871a9c144401988ea3b1401e855f1d9a1c8c4f88019043900fe326880106d60d2201eced908ea3b8c24b855e806f06242304021924a255a00fcaf30041003e5798946800f2d2c02b800704ca003c126813d0fee00dc3dd801f168a02d45a4876710c22d1c5798ad30043244c55f401f80ae001c132800f0aa20ca2003c037000e22745a44007814600dc3dd8b4915e6001c4fa89f70042007c46189250e262b2410a8b47057204fc39880e706ea0afc18483cd1321007e01085b7000e2d14007803701462d245a5844d1eae3b647438ec51ed615746df816100ae37ac78282951f26007c02c8ce50bae091c6d480ad0b1627fc1a089d1097a192c1b5865906ca08bc153851b1f16264c1e8872300d21e5c6d989a3012a35aa00fcb49168a008400780a31696001c7ab8ed9007a025402b82951f262d1c1d580b71e0a02042db801f089a00dc5798e871d8a12847b587bb0aba36fc09e8deb1ad601fc1338607034e06ac1c0881b144a36a4135858b13fe0d044e884bd0c960dac32c8365045e0a9c28d8f8b13260f4439187bf12de39cc02182c7054212ec18d85c305f629ec25f403d968a003c02b803701462d245a582951e0a00842db801f000e11347ab8af31db23b142508f6b1bd600fc032803d11d60c2c25a898110de1dd42e0403f80ae0a547c9844d006e2bcc74384a11ed61eec2ae8dbf02c237ac6b582670c0e0e0440d8a251b5209ac2c589ff0682274425e864b06d619641b2822f054e146c7c5899307a21c8c3df806912de1e5c7398db3058e268c47585d4807b3e4c2db801f0f763d5c5798e8701ea0b1c22d8e731aae02a4401821904b6162c4ff89d112de12f4325836b0cb20d9411782a70a363e2c4c983d10e461efc512886f0d89008600389f9168a003c5a387bb01462d245a58af3049a04f403980211186249433b819b145206a40278af3094204f414a805f00fd008600787bb168a2d2457980a3169601cc00389f713f22d1c76c84a1049a04f405b80b510c20a5401082af0552020c338820b009e00f40278af3027a03d4303805f059900f603f808d08b6231c4b68443042200fc10384b50156047425f82210345008602b8b4b052a3e4c78280370f762bcc039844d1eae3a1c76284a11ed605846f5803d009e0164214816d19ca10f42eb81951b5202b46b5858b134627fc10c8db313a21e5c25e8069004101fe57980c880bf023422d403d968e2d2c43080b507561284126813d061a02740d4803d064e0cac02f80d900fe081c08e8107087a068c0c58447090e1b9a04ecb4b168e10a4105819b087a027433b811d11a614fa039c4a1027a04e4410860710f623642824007968a003c5a380370f76028c5a48b4b089a3d5c5798ed91d0e3b142508f6b0aba36fc02b813d02c237ac00d82c512a6242c7828ac9159a00244958929016e0eac14a80bf0a721504039801f0b6e02043eb880506e20da473988e90c0e001c0468a00800f35ac166826700b20d3c67285d71346096c2c589ff04f225bc25e864b06d619641b2822f054e146c7c5899307a21c8c3df8a25000e1d2410285e680e700dc00d8b4501462bcc4a980b7017e14e400780b5168e0eac3dd890b169608e4250824d027a01cc5a2800f006e1eec5a58295168e218405a8af31216254c11c84a1027a033410983cb0276081c091860703220a7c33882cd033e013c46c8159041501ce51480cb00e6066c04f857b04060694084811701621204067830308ba1582067c39b077e0c1c37383b880e72d2c5a38a29019601cc0cd40cb968e06141d840c98c0e0b32051cec5168e2d1425080370f7615746df8057001e04f46f58551162a1e147828ce5016e0eac1948a07016a175c403860b143a1b8c43a824700de04740358da916923b640568af30e0a1d242c585fb09fa246c4ff8b4b1eae0d0412a82950126028c7c982c71ce609e425e864b06d601e41e887230f7e3a1c4b7404b835209b402540bb94e6295c4a98725019902a6140809589521fa414d408f95e6110c4a940799ed62d2c7ab844d0ab5003e01b800f113a)))) (q (q (ReplayFast.packedGroup 6 0x2d1c241833309e6022c43280e9139e03bc2e682890b3e17ac27240579682015c59e8855020202e4159819f11cd02e65a0805700c22c540808b4b01822d2459e8a730b4a215402e8b0f0bea2aa455a8ab30a9204d435a896d168e03b419984f30906022c344886f08da19b414485cd167e054c0a782ed051e0a6410380e3017104065a48057167a29cc2d28b4110aa01845548ab50c0e040415e857682032d040308057156604d45a58b3d0d6a2d1c2798b15066601744b68b490c0e29cc2d28855161e17d45548ab50a92022c43280e9139e03b424180ef051217342f582990b3e08341528131026e1954407810b00f613dc091814b07c903be31386e3168903b60f98047080d03a635a8b4712da29cc2d28855113e23d40dc819b02be24244c281c9080d022e35a8b470c0e169442a8811054a0fcc47a859f03a6273c24185cd0c4e22b202bc061162a2aa455a8ab30a922d045a5805701821b3443a826d04c209cc59f86c501162e5c0a2835907b22d2407486630a062d1406080b50eda02140c940e984da2cfc5a382f1035217c44e38895111e168404f857c8117015c5a580610a922c5406086cd01d22d045598631049e09cc130887515522ad454d83d91692181c0e385270666198c1a3812305da0e6428181dd074206f45a2868b092228e421e40579682018455a8aa90a922c54045813d167e21bc2fd86c5123637ac739855d19a206246df8247069e00dc12d858b08c6372441182790f2e39ec1418763169611346b480811eae1abc6728f051f262d2476c8f6b1d0e3a3c4f8829308ea0dac32c80cb13d217646d4805681172d040308ab316962c545548ab515361524045813512da084c5a28b49038e027c4308b3f112e1284236818b0a4d022e0458b4a819317c41c3819c817b2d1c17885f1138e2254080408b968201842a48a9b156a2aa40778b0f0bea2acc5a48607038e0ccc07683d900c215245a08a9b15662ad45548b49038e22ac284833309e6181c0778b0f0bea189c5f1846d0d72022c3a489b7103e206415280bd05d62d1205ecb49017a29945ac89d5044a161434d820d130a04ac06486bc817b2d242cf88f5017a16840de820d03c607a2076c1dd139e2f4407689c31692181c0f4846503a613dc1f98b4514ca0614393887b167d03b60768749103621d4407824310ba06ba076c33309e62d24106848302fa075443a886f04862cfc42e82d101da17320eac08903aa2d120becb490c0e11b40f1817c83bb2d04030854915362acc55a8aa91692071c30380ef161e1c0c0ee8b490c0e17d41128b4503a61c0439389b710f6075423641dd841a1bac3a4887b08da2cfc0c28b4483ab061459f41d383e2079420341c78c0e2d1c2f889c7038a1b043a7838909da203a0e2cb47138e17c43138be30d72085c33240ef8bf621d407740438bd6010a0cfc19f167d066e2d288551166066a0dcc89f01921b5a0cbc0ab032d06d61d4824f04b1035e179856913c2355c06b41b38c5a18a451741b18bfe207443d41a9968e271c25c417f90ba2d1c2f889c708422b4c202817e834b151c07e8b470be2271c21086b5167a1e2442e8217086101860308b44834736a4228404b827a012a0cbc87f04da1b32030c0611682065c3168b490c5228ba0cbc061032e2d0435a8b3c833f052c23c4197968201845a48827032e025459f419d912a173a0cbc8271696151c21089f713ea271c2f8813d015613d45018405047a225c0c2807507dd04760a2835880cf2cf417b886280c301845a380fd169501865a0806100ce2d2443787bb013e26dc048c7e9012a110c1f38b4b0fde1fac14a877f07fd019e5a48031168e0ccc030854305b214a459f8b4b00ce2cf431f82d9167e126c0aa801708e6150c1ef81c70666100c16b8503099a1b9c04587f7112e024408e881282b321543818949032e0832030c061169104462f2845480c32d1c5a580fd00c22d0459f886f02b204420cdc20d0bd610c20cac86f0221064e06083c516960f642a3833309e6121415b83a1037a12445ab84810406071443841118f7617d425480950fd21f544db896d0ace110c40f881912462a0c1f386530e4e1fac3f8811082b3018459f886f16821cbc39a844317e22bcc3dd85f5095202544db887712da0f9c40f881909ae1fac3f88a650aae194c088c2250d7a1baa030c547168e0ccc5a58b4100c2056407e8af300c22d040888095011a159a088c111168204f401886070a8e1c5457987bb03262d2c0c28b468327172c11d846d049e09bc46c87551042048c0c94159967a21541ff810b14e609c4473805d0952057c0c882eb13f22184233889680c32d1c5a580fd02ae018408881570c0e2bcc5a087bb0062151c38a8159169606145a341598b9608ec236824f04de23643aa882102461da40c94061967a1c7c6b58b41022211e40188f050d5e33942a38deb1f2633447ab8ec51ce6062426f825b07820d3c23e89ff04f212f46aa80610f2e11640c0836b1cf62cf42ae8dbf1696113476c8da91d0e074c74785d90142056476685f30bc203e41aa85070195064e5a383330dc60e845a584f309420f640de8139009e13a405e819b0a0613341a883610902067411482f9060212fa0c8cb3d00ba29cc480418b827a151c19983d91156061428485030dc611b41a381e7096a16ec2e0418590c2) (q (ReplayFast.packedGroup 6 0x1344678f9302aa252a01fc05716962cfc0048b4909520a6c2cd820f13ee25b44fa84f513f21eec579889d168e218401f8deb1ce633440c48b3f1ad602bc12d83c1069e162c4ff827900ae2d2c5a4889d1d8a12f40048b4710c2181c57987bb094211347b58c0f1e0a0a5409e8161030a065c7c9846d010226dc3638da91042013c00e813902d900fe59e803f10aa29cc17b808b0d921ebc2ca810b041a119c02381f3112e0dec20f817c80332d1c2f884048013015c00480190aa22d243f4806480933b1473d84591d1e0604024855480cb1eec579860710de023c162872f0dee2984022c7ef102d00665a28019167a169442a8b490012015c2fa808300ba1c7c53982b300f61e4425487e912da110c07489c3084a03b44a9888309062c3c2f585fd08f6194c41485aa80672cf438f807b0f222154159805d010612a43f4896d008a110c0748b0f138614bc44d401996960a545a5805700122d2400c898900663c146f589fb10c2225c76c86cd04ca36a43dd8e7319a2062401b825b0782118c2b5864113fe09e43578ce51ad2020406b8e7b05060a2c2268f931eae003c7438f6b00a725bc7628e7b08b202e2019c7e909522d1c2f889c715a6244c3e382c50fbe250c55e8589161e03ac4aa895d085612e405e848301a616c431383e10d3500665a4800900662d2c14a8f9300ae1eec0048b4910de003c5a38f571e0a2d2c430801880672cf409d85a50f762bcc0d885f50e3e29cc03d85790f2200cc43789b7044a0244587872680671eec57981b1167a169453985790e3e020c2fa885510de26dc0ca8225103e2c3c03b40199696113402b87bb15e606c4362891b1bd639cc6df8cd103121574123834f001e3b147b58da9015a162c4ff8279097a3a1c4b787bf007a3b344f88e8f1cf61e5c6d98179032e00da004cb450012152c02b8551169200cc004805716922cfc5a5813d003209943fb86af1bd639cc6688189167e35ac057825b07820d3c6d489a513fe09e41248265022a058409e854b1f26150429c85511eae113413a812109423394040804f1026014c0b681711cf6355c141828b078e1f9c0898b3f027a3c147b5817700c90066004805716921eec0078ec51b523c147ab8deb1ce633440c48b3f1ad602bc12d83c1069e162c4ff8279097a36cc3cb84591cf61abc02b855d1b7e152c7c98b850aa22d2c22680190bb21f9c7668f6b0aa900ce59e805d019a254c5794019967e058409e8d6b19a2054432b826d0816016428c84ab02e2355a004cb4500662cf42d28855167e00641328b491eae2d2c02b86450d6a01345a38f93001221840aa82d907ae12dc53e80f108ce1004206840f1062222445c8a5112a5013602e8b3d167e2d2c02b8e7309521ad44b68b471d8a218401f835b19ca37ac6688189167e35ac057825b07820d3c6aa81690ad627fc13c84bd1db2099432284a1024211347b58f05009a29f41ee81051b5205b445380db025500fe59e86b5168e21540ab88e7029d00ce59f801904ca2d245a580570f121b3406180c50c4e061408f8b4700022bcc0a54019968a015c5a48af30f7617d459f803f167a017442a85a514e612a4303896d00323e4c004815501c6226c367895315921ebc03d80e9161e1fbc4e188d9101e00cc47f4019807e015c5a4817f1ad633446aa85190f76003c59f8189015e3d5c7828b4b1bd611347b58018829f055c0a9814f01d2225c1bd82ea82ff015c3dd8b49001e2d1c59f80c106b60f140ab8153029e0dec0be40199db239cc668818904b60f041a7858b13fe09e476284bd19ca1abc0bd87971cf6116414180191d0e3a3a01fcb4b007e0a547c9403f9bd633440c48b3f1ad602bc12d858b13fe39cc02b87bb1692003c762813d06b61abc0408ce502f61e5c22c8e7b0c0e0f041a78279097a2d1c579855d1b7e3c145a5844d0942061411d846d11b21b1c6d48821009e0bf409c85d902da1f9c76680f907a200fc76c8ee282fb2cf442a88e70d6a2d1c1a3893101d105de59f8265022a048443086450f52047c0d5807d041610a4154829f0da60b0c21c83230a1d057e430811e80231efc008405380a6241c6f5834b01a204dc6aa414b8be210144df413782c2068a095c4590ba102e67478018811717ac35386d1126a0a22030c1ed0171015e02b8061162d015e0458061156a2a6c5a0812b00c2022c02b8ab316822d2c09b80fd027a2cfc3f48b4705e2223c21584a9169104de02b8b4b01fa022c07b8b4100c2152402b8ab3168e0bc40e2888f026e05fc3c44137967e1fa421584a9169104ae59e88550b4a1b8453982bd09fd040652888e681d32cf453988550d0a066a045cb4101162d2c59e80570d6a03f45a3408b968201845598b4900ae15240458b4b15362c3c07e80d3827a2cfc39b85f5168e06a405e85f1138e16842d886270b1210c4366885110ea217c069408b96962d045a4805700c22acc54d808b0c4e03f405e408b80ae01842a4898916822d2c0458b4915660f8407e81a9038a022205ec5ef0179022e0d28b3e80af01845a0805701162d245a28aa9156a03a414a8b4a81d32cf442a85a501c72cf440d8607101e29cc22b40b982ee1a4c106408b96820184559813500ae2aa455a85490bea28b45288a4f162a2c3c5a4808b00ae2d1414a8b4a81172cf402e8b4b00f621542d286b501da) (ReplayFast.packedGroup 6 0x5cc20d40198012009c5a381cb039a00640198031169100ce3b680b4803300640008b41169202540198deb19a2062400480271b5202b40bc856b13fe072c0e68b490eda2d0400c86af19ca2d2c5a3844d10c23b6444b80351ad2020406b8f6b1d8a39cc668818901aa0d3c13c84bd08b23d5c00080311e0a3e4c743804c806b073427184a100ad009e5a38b4100022d2401383c501820d1c00c80090e1a2bcc0d88deb1ce636fc66881890aba091c1a78b4b1f263b14018886f1e0a3dac22687491eae246c6d48e87015a191c2c584bd13fe25bc3df803d1d9a27c47478e7b0f2e36cc0d680371aae023422d4027969200645a0800100121c3457981b11bd639cc6df8cd103121574123834f16963e4c762803110de3a1c7828f6b089a1d247ab891b0c8e36a425e80ad02f2162c3cb810f1cf611640234019801200645a58005168d006600c8b3f168e00245a48035004e273c028826d016a121416d82d500c60dec3fc894c80a3000400c8b49006a3c145a08ec51bd639cc6688189167e35ac057825b07820d3c23e89ff04f212f46df8d55167a3e4c67286af02d23a1c3cb8e7b08b23a3c0c080a11d9a03e41e8835700f1009e00c8b4916822bcc7628deb1ce633440c48b3f1ad602bc12d83c1069e11f44ff8279097a2cf453988550b4a2d1c004870d004e0f14060834700a2115c15e86fb099d01465a08b3d10aa29cc2d2806111ea002438686d703361a2409887ed136d00d65a0801b107a27d403b4027968200046688d55167a01747c98ec51ce6339401384a90dae05a47828f5712da17ac3cb88b308b2297c0c084f106d63b3407c83d100f100660048019168e00145a54019967e04f45a080090e1a2d24579801904da016401a881b094224741c081230d2219a201acb3f003204f413680c1078a002401a82eb085a018c4a6876c806b2cfc5a48019006a01641368ec51bd639cc66881891ad602bc12d83c1069e11f44ff8279097a2d042ae8dbf1eae058409e80011f262d1c01880b5018203d411f86171b5236cc3cb8e7b08b206041b580511682002438685a514e605c403081a10d12299a028cd570a32195c2ec884b1d9a03e41e88078806b00c478240199bd62cfc66881891ad602bc12d847d13fe39cc7628b410d5e0204672817b0f2e116473d8b49169600c478283c1069e09e425e855d1b7e3d5c0008f93089a3dac01e8ecd0fce17646d48052800b218404240019682001402e8001168e2d245a58b3d0c0e00d45a0805d167a215441e86250032019c08080e500a100d6579804314e6169400481d703b20b7c5d28b41040e225c107812d084610cc25a85e5146608240e8803480ef2d0402e8b3d10aa18ac033404390c22d1a01ac1c90ac50016000800903ae076416f8ba5169611dc1eb8778800300245a38b4b01162d24002803503962d042a584a90e1a17d404a87e900020a545a54001967a017442a80830e3e25b42218209056601ec07480010f22273c4e188970dc6109453c8747161e14ba01ac54b05b202d45a080090e1a2bcc303886f130221ec14a881f10322cf42d2885514e6109c25887ed0b821b5c18a84b513b627544e6896900ee0cdc3674005968e2d2c00480051742072c0e6814c800b022c5a38b41169617d45a484a900121c3457980050c4e188409684b5052a2cf402e85a510aa29cc27a896d0886038c38286cf08762b241ff807b01d207243f789c307e626dc1008086800b022c5a38b4b1692001414a8b4a800b2d042a582d9016a2cf442a804300121c3457985a501c612a459f805d12da29cc30385f502aa0f5c430877302b2270c00284a900ba25b459e8a7310aa169459f81550e1a087c44b87c100da016c409804908861b3c07680dc800b04b449884b5066e001442c87050d9e08344398ac9006a01ea045c0311691015e090805709a902165d086450ecd015e0e681cb174203cc3b340539ad62cfc357815080132d2402b80091682013e58b860909521ce439d8532809b11d4029855f0a9e1c8a004c0091681012646388ce808f3a3c288803c807f0a6c00d4009969200c40044027967a189441b86ad0d5626e42d288550222095c58a8a730032019c37089f5125e24144a987a708bd00663128a851372230c0cd4011938e0322004c009002202545a44011968a2d2459f8009169612844fa89f713f212a427a829b12da166c01f85390a82004413281210892009c59f8265094204f433a84950fee069c0bb8018804f2cf442a8a730d6a0bdc46784c7168e016c4a5886101b206643fc81b7004d004601f854b1f26015c5a58b3f00122d24254829b13ee25b44fa84f5089a3dac7ab8c0f1bd639cc66881891ad602bc12d83c1069e3c142c5889d13fe3b1413c84bd0022015c0048b4b167e2d2444e8b4710c2181c579803f170a12a414d820f094227e409e80ab040e0dec02380590132102c0428048808f015c5a58b3f00122d2444e8deb1ce633440c48d6b015e096c1e0834f0b1627fc13c8ec5097a00fc2a58f930d5e11347b58f57181e3c14672808102f61e5c743804680232cf442a82f71d0e010c364859512de246c2b680111d1e39ec3cb8da91b650126166816f08520592023ced9009100fe0048b4b167e27dc5a484a912da0a6c4fa84f509423d5c01f82650242011c13287890d9a061400c4047967a))) (q (ReplayFast.packedGroup 6 0x3dac0008cd103122d1c5a58f571682113458a8f05058e0e9c4308ed9016a3394357801904b60f04007886f00122d24002800116962d1c0078b410952303c1de80130aa22d2c58a82c710de0e9c1508af309120434008839512d2031c061828d02be1dd44c04013967a215438f813b12da089c3b2845a801335a4165856b13fe0d044e880131136007400082c7016a21842448143020e225c0ba84bf022e138c25a8008803b2cf46aa856901a236a41e380b11f2607040ad815d112e0df2009c55111a6004c50283948027234c063800c801f33440c480050aa200045a58b15168e0b1c05a8ce50d5e006412d83c116923b647828b0f160e2d042ae87bb089a3d5c7628deb1ed62cfc6b583bd01023e4c0bd856b13fe0d040098b3d1aaa215474389d1097a36a406d80b1141601a41e381811afe36043cd8515031e049c3d9800f00e5004e59f84a1169621841d382c7054212240da810d002222441ca85290186061444b868100d601b410f8263148500465a588d3066a0dec44d868109fa2562006c86f11a6110c4b485b3051900262e0805b04f900165a0800516922272002c001169200145798b4100122d1406082c7078a21f404a895280132d245798b41000a03045a38001167e2d1400a82c7078a128402c88eb10fa0c3c157889b12a627e4004800d002604fc0a34009967e016413687f9129a24741fb842f05d21072002cb41169200747628cd103123394357801904b635ac040817b0ad60f046f589ff0682274425e8b3f1d0e2d240008b4b1eae0ef47c98009167e00045a48b4b077a3e4c5a38b4510c211347ab855d1d8a33440c48ce50d5e006412d8d6b010205ec2b583c11bd627fc1a089d1097a12842548e871ed600441328121000a36a40108f05003e27e414d8449006a355406d80690aaa3b3402482e512960f1c3fc807d037d007e59f800116922bcc5a583bd0952254c00f892905ee0642008cb3f00022d2c1de8f93168e11347ab855d1d8a33440c48ce50d5e006412d8d6b010205ec2b583c11bd627fc1a089d1097a3a1c7b58dbf0f2e01a40198f050aaa3b3417285d91b52014a004cb3d0012004417280691d9a009c0188f04806b2cfc132813d092a05c43fb402196922d2c5a2812104ca218430384a1095200041638021124a00fc4ec89f908760d8c466894b055e112c02d87f904fe01f418c403390aa00045a48af316960a8430387bb168a128425482c7124a00fc4ec86250cee1664466843b10b20abc33c85b50706173200fc489092a05ac3dd81430589006626f8036802337ac09b834a801f17ac40e85ff08f6155c35d85aa800300045a24009967a2cfc0b08d6b0d5e33946ab8deb19a236a41e3400180122d0400086b5167900260048b4900022d040d940098012003c0008b41039e2d2444e400f96922d0400780110002227400c801f0be2271c3f486c10c3e2b4c04f87de803f00243728ba5168200042f889c700660ccc303886f0d8216c420b82e0803300045a08011138e17c400c401180122d04000800f169222743868af30c0e21bc0d881db041a004200cc6250d81005e2d2885514e61c7c01c400f80022d04004870d167e003c0e78ad31692244c3a388b9010a128409082ab086e0f6c5a5400f9ed600245a08001001e2d2c00b801916923d5c226854f1e0a1b946f58b3f19a206246b580af04b611f44ff82d31ce639ec14183c1069e09e41458da9174a15746df8f9302c2136c4d680530d6a17646ab884b0226017c326836b0cb23b64065401980022c540548b48802f2d04000889d1691003e59f849b027a002400781d903ae0b7c00b8b4a801f000400c8b4100121c345a48a47001d006659f849b027a00045a080090e1a00640ec81d705be2d2c00bc477002d0066569801f1691000600c8009174a15440008b41169200763f4809500c9000600c8009046600240008035003208ac01d4001967e00d402c801900122e942a8822b044200045a0870d003a2cf402e891d02462d2457984a90a4e1a544b68049053602ea00ec01900122e945a48551000200f45a58f05006a2cfc02c822b044237ac7c98ec51ed601c402584a1123a11340b6812315e62cfc0b08cd1031235ac057825b078239cc1a7847d13fe09e425e8b4100121c3425486070a4e0e0434486950cfe36a400e85191aae169442a80490cde0a6c3f882c4807b00c45a44035801200d45a38005169500d66d4803500622d2201acdeb19a2062459f8d6b015e096c3578ce5010205ec2b589ff1ce63b145a0879708b239ec2ae8dbf02a217644258ecd00320f041a78279097a00245d2855100023e4c7828b4b1eae009e7b5844d0aa9006600c802716820fb2019c6e50169009e00c8b3f16922d1c0198027001208c41168223039e1b9431184bf096a21ac3038699123a048c204403380322d045a4804e804f2d240184019804e002400c8b41039e075c0ec8b470e1a2d2401a80330dca1fa443786070dda2d2c4308af3112e06c44c084bf0dee110c25a86a2806b2d2401840279692002400c81d7168e2d04017803109521b9401a8b41001200645a38b490062136c57984d90986181c0134035967a01745a5804305ce225c1078423097e0824221889f096a033a013cb4b167e04f437281d709421a94173889700aa22a425f83950c160b341e181bd02ce) (q (ReplayFast.packedGroup 6 0x1cbc04a808e800b000c2a38b49000a30244948007167e15443f480950886247c162860710de277437b8044800b001c59f80030aa2151c5a48af3012a254a001c007167e0fb45a4800f016e0014004824d001a2d245a2800b169202dc5a28005001209340068007167e073c3d58149048209741348011168e2b4c00c80031696004c00a86e28017005c5698b4b0036269c00c83d90f7602dc5a280bf000a0024126800d000e2cfc00e802f10de002a00ec0b7000a0024126800d0f762d1405f8007167e1a34437800b01ea10441c984b50c0e16c434d8133147628d4413401b962a209c4fa89f70055005e5a480b7168a00145a389a716960f6400489990f7602fc57986cb0756001c59f81b1049a003443789810c0e008408d89b7024600b424c8821000610a4105820304a6042425984cb02c6281a00ac3a509de073c05b850d07b226342758491004e110427382ab023d004e05b81cf0d1a02fc58a89d913de18e431a829b0a1a265c1ec85670946009c273846f0376047a008c0b7017e269c58a88c300262d2a002c007167e00145a48024800b004405b8b45169202fc0028007167e00545a480b7168a0014461800911c21eac0a28a1d168e227200ac09f026a25b2008c00707da2cfa002cb49002a2d1405b80bf0046002400a889d168e02dc5a280bf0f761c140038b3f15e606c41d584fd1d8a35a42ae8dbf04ce09346f580050012005405b8b45017e1eec3828b4b000e2cfc00d89f513ee0a5400840059e0a1b8c198833509c60bbc3ae801700d601bc6d4826b0b1627fc1a0801d1ce609e476c891b1eae2d2c7b58295089a007c00287bf1d0e25ba011cb170fb627dc4fa88ed038500762968b4a802f0eac3718335143a1db446f870b072e016c25a85c08023004458a8acd0f7621bc39889b706121c9c3f88a8114ca123c2574015969200545a3889c802b2d14004824d016e001c59f83ab002e2d2c05b8b45169202fc0048007167e2c5414a80130f8601fc4788014802f1b8c198833509c60fb426a40158f861ccc58a801510da008c31d82b506120fea009c01d16920eac05b87ab06f6078c4a8400d89b60032002c1f50009003e0038025167d00260038b3f167a005c0098b471692001c59f8b3d14e6003c1c38009168a02dc05f84b915a6273c5fd83250bde220c5a48af314e6227430384071132119445084b5014e0b04463859d058e23da004c007167e2cf45a4801100262d1c539802915b6243c00789b117b60e1c05286bf128600242384013816e2d1400989a7100e001c59f8b49002a226c59e8ac9159a1c7c01889d5091601ea018cb49002a181c44d8b3d15922b345798a730e3e15bc0f488831306122c03d4013969224940098b3d14e62d240038b3f169603f457980e7110606c43dd40139692001c59f8b45016e006c57980bf006100260098b3f0e3e1c7433586b30b7a08242458a810dee0022018cb3d14e62d244ec871d053602cc3018128804b2bcc3dd86070049006600c8931097100a6539800f003300645a34027823229b2012c0ff01f603dc437802c80432bcc073401993621312007c4d11679003608e8960800b0dac002400980522cfa002c7230cb20f440108993004a0ab2000c00500020f645a5400180022d1416380050a8e003c00c8333074e00244378b4b168201042798521132e1eec59e8b490e92215438f8a730c0e2bcc04f878f0576046c46880ef001a16e2004c001003200145a283390a8e003c19983a700122cfc5a4860715e62d2c5a0804106fe1eec59e828f10aa00c45a08005168a003c00c83330002010459e8855074e2d2c1bf828f0f7614845a48af30012181c312892501ce046c4ec898f0ab2009a018c8d10dc612d431380c5112e0b9c233855902160b742df8a9f103a07a4013c20d09060494350400f800a00641998001074e10845a08ad30a8e2d1419c8b4b09e60a841ec8b490c0e2bcc11a802711a21b8c25a8627112e07a40078b3d09122562013c09b162a1a7c0134019968e2d042f88ad30f7600145a583d90012026c21080010a8e006443783ed168a0b1c5a4860715e608d40198031005a1aa42d880890d36189c25a89c505c2163419f84db067a130401a8b3d10aa0fa201ac54716961224271841502160b22018cb4712f200c2019cb1501be223200ccb3f168a006459e8b470d6a2d02018c1d309390066000800516962d2457986071682151c1638b470be22b4c3dd809b0032043409e82d1025e0e2c22989cb05220b9c23686b90592202c218818d059d00b6375820d0dea205a007c855001e0382013cb150c4a26d433d8916804b3e2c04b40219f260d9200fc093169500465888010803b072c4fd401593b60092009ca710205002600080050012004c04e8b448027151c002401195060c12004cb4700122d0435a8b3c80132d1c5a28b4916820064000802d0f762b4c00284210be2004c1e282c7030e030400a89c5167e01d41f782e710de1b344b5826104e60e2400889ad09820022008c313162a22343178735002100665698421162e18a4423882f13ea1a1a00ac015027a0b9c23c40138a8e0012008c5930b5e09ea004cb4b09122854004802d075a05041c54005968200140278b48801f1eec40d8182800b00145a24009858e0e8c05140059692001444e8b40800b00142a88deb1692) (ReplayFast.packedGroup 0 0xb410002000c0038b3f0aa2151c5a480050e6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808500000600000800000a000000000000080084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808500000600000800000a000000000000080084000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808500000600000800000a000000000000080084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 103, 157, 159, 183, 205, 206, 228, 230, 235, 243] 0x808500000600000800000a000000000000080084000000810000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
