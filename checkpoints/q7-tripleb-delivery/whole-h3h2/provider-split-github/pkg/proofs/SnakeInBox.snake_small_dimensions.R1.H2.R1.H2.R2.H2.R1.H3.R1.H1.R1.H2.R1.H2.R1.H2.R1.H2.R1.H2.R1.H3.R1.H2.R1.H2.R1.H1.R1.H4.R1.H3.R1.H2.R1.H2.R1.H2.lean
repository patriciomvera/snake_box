import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1111c7)) (.fork (leaf 0xee1bc34867) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e434859) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1de39c71867)) (.fork (leaf 0x16626c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a432849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22a453889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x6a054)) (.fork (leaf 0x1e22c457831) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xbf57723a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235469855)) (.fork (leaf 0x1e61d439853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc778df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc6d8623e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635469853)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x104147) (leaf 0x2023f4768dd)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de344678c7)) (.fork (leaf 0xde1ac3184b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e2444788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c4b857)) (.fork (leaf 0x102175) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762d4598a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xc357f23c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45b839) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1622bc56831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xba56d236)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b435865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1da2c45682d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3a473867)) (.fork (leaf 0x16228448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xca58d240)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646a859)) (.fork (leaf 0x1021f43a85d) (leaf 0x131832))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1141fb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1b435863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39471865)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0x11719b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea19431825) (leaf 0xc157b2f4)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da374668cb)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846f8a1)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc568a9) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x115197) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a224447889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc8589310)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c237c6789f)) (.fork (leaf 0x20220438841) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1d3)) (.fork (leaf 0x10416f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb4561234)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c678cb)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca31452865)) (.fork (leaf 0x15e27c4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62f45d83b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc4d82302)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1161a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ce39471863)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4e01c)) (.fork (leaf 0x1822c457891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1722844c889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbd5732e4)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c64851)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x109145) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2f45682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c638a7)) (.fork (leaf 0x12e25449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43b859) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f821) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x121812)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1181c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c62ac51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10f1fb)) (.fork (leaf 0x1622bc5388f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1d239c728e3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x73066)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a472869)) (.fork (leaf 0x17626c4581b) (leaf 0x13b846))) (.fork (.fork (leaf 0x10a163) (leaf 0xc05792f0)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e634c59873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61dc39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e27c4b817) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc758730c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1121dd)) (.fork (leaf 0x2022043c871) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c69893)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be33c658c7)) (.fork (leaf 0xde1ac2582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4888f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x109159) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc3d802fe)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a23346284d)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722dc54839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a473869)) (.fork (leaf 0x1722644a889) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbc5712e0)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x103145) (leaf 0x1161f7)) (.fork (leaf 0x1da2b45282d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a22c448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da394668c5)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xcb58f240)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105603262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a25449815) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb155b2b4)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3184b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f89b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x11e88c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3346584d)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc56891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb956b236)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45282d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f899) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x120890)) (leaf 0x19e32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be35c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021c437831) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be33c6388f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12222408809)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1131ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11f88e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21c434865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45a899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5b036)) (.fork (leaf 0x1e22c457891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11d80a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc558a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c53867)) (.fork (leaf 0x1a625449883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43a859) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023c4748d1)) (.fork (leaf 0x15629451883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xcd593242)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 8 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1151c7)) (.fork (leaf 0xde1a433847) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1662ac51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde19c17827)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1622bc5582f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622a452889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2344580d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x72064)) (.fork (leaf 0x1822c456891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xbfd782ee)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x116a2b)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12223c46889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c63897)) (.fork (leaf 0xee1cc33857) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc758723e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x2022043f841) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f4768bd)) (.fork (leaf 0x15e29c4782f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de37c688cf)) (.fork (leaf 0xde1ac3182b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a472865)) (.fork (leaf 0x15e27c4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2ec5583b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0x108175) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3946686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc357f2fc)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a23346288d)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc53827) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x1822c4578a9) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbbd702de)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x112a23)) (.fork (leaf 0x17a2b45288d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a228448889) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcad8e240)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1b43584b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11218d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4d897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x11e80c)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c4578ad) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239c728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb8d6a236)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1f62ec5589b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x120810)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12622c41803) (leaf 0x132834))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x108a0f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de37c678c7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc33857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x18620c21803)) (.fork (leaf 0x16a2cc51833) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10f1ed)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11f80e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15229c52889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5a034)) (.fork (leaf 0x1822c457831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbdd742e6)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c63867)) (.fork (leaf 0x13625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43a869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768b1)) (.fork (leaf 0x14e29451883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x121892)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x1c62cc51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646a899)) (.fork (leaf 0x104a07) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x110a1f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16a2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104169) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2444680d) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x79072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239464869)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc0d7a2f2)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846f8d1)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe618c29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc78881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59893) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de39c678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc7d8830e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2022043c841) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x10116f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11a804)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xd618c2582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x1762d459833) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc4581300)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f22e45b899) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1622bc54831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbcd722e2)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b44682d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x340580a012223846010) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844f821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcbd9031e)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be344678c7)) (.fork (leaf 0xda1ac2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3945a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e2444788b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b857)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459833) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2844f897) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc2d7e23c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x202384688a1)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e460881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644b889) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb9d6c236)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x128820))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622b44682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee15c1b817)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4c821) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc9d8c240)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xea1942a845)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235469895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc658523e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21e434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e639471863)) (.fork (leaf 0x19a2444688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x5d03a)) (.fork (leaf 0x1622bc48831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126645488))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d88a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a625c49883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4748b1)) (.fork (leaf 0x15629c51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xcdd94242)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b0a17fc2ff15790c66368860886070c0c58f8304862f3be42158efa862b3d0c2658f44862327bc22c430f90d22d34433430d908a2dfc421430b9ea606fc7aa43098f520bfa180c6eb0dd205fa17fca650c621c5217dc86f139a211a17cca6115a50bc659a836085df075c10842eb93a2275c56183a508b50ba634d8b630d390b96436886f15a50b6e4308b7f10bd0b663f08a3b12b90a5e14b8ac0841b0a7410642d5957a1b8c5328714855b06fc281406980d216445604293855a0a4a168c485090e1a6a167cabd14ce1c52162c1990db2184430442ab8c5e05fa153c62d0d350a9619c833503010a8e19b84dd06510a8639d829a853f218c5bd8866853b25044a1817e853721c44358182853315144388848852b23bc14a4297827e22f414ac8f303050a4e153817c85231a945af869e851b0e941e08ac3149a09fa142c4e7095d09fe3ef89ab12bd09ee1d5893f158504fe56088b9027e22f213cc2db05b205f213bcf751f0907ae0f58dac84eb07ac6d5427383d636a2138c1eb1b4d036606c8cbc84df036465d426781b232e2132c0d9196d097606c8cb4839f073c657425b839e32b212cc1cf1955095e0e78ca884ab073c65341d183a23242129c1d1191d09460e88c8c849f0744645424d83a23222125c1fb186109260fd8c2e848f07ec616424583f630aa121c089181d07be0f78bfe848307bc5fe41f783ee2fc20fec1f717dd07965f081fd03ca2f4a118c1fd179d087655a828c82372ac408d420d94c61fdc4cc420b91220e241af420785c205f20ffc6270d4507e62f885f315a507b66e287fb1b8d07ae6d080011b45079e1bc836483c7018c02f40838b4a020c55e41d1990a066464341cf9946329431a41cd99262bfc64a40d99962069c659408b81b2316a005c00b18d6316c0e6800b03d207ec635808b184230c4621800b18da312c62a41cd986a2be461b408b98b6305c5768c18801707fc04581fb186607a461281f9182a07bc60281d1039e078c0f381eb039a002c7c18f811729002e0058ba2839b07345d841eb83d62eea0f3c1e71791078e0f18bd8839f073c5f441d183da2fda045c1fb03d202240f781f7188e312461b8c311842308c60c8c1117fe2fc410381e503a22f445e98bcd1782022c5df420797c2174c5ee41ff989631620fec1fd177a06145df41fd83a22f020fdcc27033630a20f4c08903f2304a044c1fb03fa07a40f281d117c62f945ee8bd117a62f345e08089177d07f60fb8bf283f707bc60041f983f207dc0f68bf483f307bc60141f797d6000c5f641ef97f2061c5fd41ed839e07a45f341cf83c6073c5eb41e383ce078c5e341e783d6079c5dc41eb83d607b47c08f7f172507b60058ba083d707345d741e9839e07945ea41cf83c6073c5e241e383ce078c5db41e783ce07a47bf8f7d172107a60058b9e83cf07345d641e5839e07445e141cf83c6073c5da41e383c607947be8f7b171d07960058b9c83c707345d541d1839e2ecc0e881e31ef23ddc5c541e380162e620e8c1cd174d073e0e781d11ef63de45c641d180162e6a0e7cba9039b2ad45d2400b95622e5a004c009168e002a0e2c009168a002a0dfc0091686002a0d8c0091682002a0d4c0091672002a003c009163a002a002c00515c6001a0d3c00515c2001a0cdc00515be001a001c00515ba001a000c00115b6000a0ccc00115b2000a0c3c00115ae000a0c2c00115aa000a0c1cab715662b3a0c0cab515622b320bfcab3156e2b2a0becab1156a2b220bdc00b155e00220bcca9d001505de548800a82eb2a2c005416d94f6002a0a6ca790015052e4ff800a829327dc00541479252002a0a2c817000d050e40a80068283204c003413f9022001a09ec80d000d04ee4058006827320240034137900e001a09ac7cb000504ce3e4800282631f1c001412d8f8a000a094c64d000d049e3258006824b192400341238c8e001a090c645000d047e321800682231904003410d8c7e001a085c63d000d042631d8006820f181400141058c06000a081c601000504062fe800281ff17ec00140fd8b7a001a07dc5bb000d03ce2dc800681e316dc00340ed8b6a001a075c5b3000d039e2d8800681cb16bc00340e38b5a001a070c5ab000d037e2c1800281bb160400140db8afe000a06bc57b0005033e2bc8002818715d400340c18ae6001a05fc571000d02ce2b78006815f15b400340978ad6001a04ac569000d024e2b3800681231594003408f8a76000a046c5370005022e29a8002811314cc0014087800e14c40024085800e14bc002407b800e14b40024079800e14ac0024077800e14a40024075800e149c002407180061494000406f8006148c000406d80061484000406b8006147c000406580061474000405d80121464005405b8a16002202cc5090011015e27e800880ab13e40044053893a0022028c2950009013e12d8000809b095c000404b84a60022024c24b0011011e0a08004808b0434000404382020002020c093000900f604580048073021c002403780b20002017c057000100ae02a8000804f014c0004025808e0012011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x15be490834e863b002418e456d8d6e07046388c6f0bde13540778ab88ad70cac591832c8ad30cbc57583288acf2aec37f8b4f0df915963d6800913da247c5514563896e2b1a191c943064512d625a8ac6895f12bc563454b896e2b1a2a4c71d1579151e37d8aba8a7b1be455d453b8dfe2aea29cc71b157914de38b8abc8a6b001c3dd453380021f320d8c1b1140114c64af8ac28a1b06fc53e41c5838a1432068c0d1157114be45d8ac084bf000412f452d917a2b02295c0030aed14a60cc810e860f0c1c5604305860a2b02293c1a70c9d14960c3805e8197032c55c40d581aa2ae2066c0cd1571034e0698ab88053061401443f587ea2b0a291c1990c1107d60fa8abc83e707cc55e452192c22b0a28fc963158514764b28ac28a37071454b451994562b1a28bca2f158d14565138ac68a271bdc55d451192b62b0a287ca31158d13ee5168ac6896328a4563425189622b1a123c1870b0907de0048510814309440508c7918f631c46378c4b157203a462d8c5f189e07dc61a80ad186d02861238c5b09f62ae46258c4f03ee30d40508c368a1708dc10d40b5958e299437183fc816302d4058817c8a130de41b1450799e61ac467a42d985b22b0a281c3a902f914060c2881f0aba14f20ffc6a903fd13fe148840f0d5a060a24ec49d17bd091e1238c62862b0c547a444fd862a3d1a27dc24718c9121e2438c0a888f111c60d44f995821f8448888b889ef2aec2c784f595761c9c37d44eb95820de43f088c089d3351c3958d4889bf39a447a8e6a89bb212c01a8ab889b7157c4f1869a89ab1afc0e48183000a0602269cd8704763612268cd551aae351c6a48d3b163234ca267ce1710e63862266c90115a5131e041807f098b1c5455e44b386be2bd41b444ad8b1e244421dc29b0876060a251c0b7043512861638364893f11845938458859f2af42d182ce847708ec3d58abc8667088410943098442084c124c1e103be05f20e5c4690396063a121c6310d3507ee30a8aba83d3061429e41d18f2e1c8c38d41cf95761bfc5ad86fa839b2aec51e80d98c2a1bda027c045009e05f205ecabd0c521c9438c408b86122af2044c33706662b42005c1cd093e03640e781ef194207441248243001602240f481fb190231bc6418c351896022c61a8c6f180e02f455c408b981e308c0458c3718e2172c60c408b9862307c6178c4518aa022c6334243848630fc6258c528493312c1248c5518d2002c641449f82c6332a0e6ccdd19b6127c0e68ccc893f07bc64e825b04de094e0b18cc883df094c24f824718d207bc1248c56893f31fc1238c6318b631f46388afb18dd091e0f78c4b18a507de0f28c3a83df07941218c4083cb091c24f84a103de07dc24e81e48943121c606449f888e307224ecbdb0ac22f7224dcd93000e365224ccdd3000a3752249cde11042378a248cea112423a8a1fdc3fb15863c6c4e98f1887f73c642388f1a862b0c547a283f31e850c5656183151e8a0fec7a14315862a2b1a247cf65038a3d9a125cf6d00123dba124c243188a092c22381e91841090e124848f090e090a247c447183d121e6038abb181201a455c4163997e058c6604479957628f422fc61d0ded113e55e86310f361c72223cc1701063062222ce111c4a389c70b8e191c162cb4701443f957a18c43cd82d4887b066c0c042b1958e28f43668a2e85070a0c158825e88771f6c4264439921e2434569443587f6281425b44338e4e1c9414d443190fa2b4a217c85f10d21554211818310ee2b4a216c145030510ae4348863027a10a62aa8182884721d421144278dfa2aea212cef9087a3bea211c87b03051086560858f1216106220fcabd0b2e1784079871a883b2aec51f86f8823f3be42188efa81872aec0618183023e049437c441b8d3e103c061818288332b042098b81117d105e07380fb0bc11056201873d05c9104e45b8ac0881f1a6c085869e88071d043a2829a88031ea4315869a87ff39a4735833b12122b021fecac7144e2e04517420785ba081a1fdc4c507e62b0a1fcc4b3158d0146192805106550fde084811f0d390fce5278aba83e304bc0f843f18146029c0be43eb877e0ef40be43e788d211cc56843e39102220c0c140e38bc6038c2ef43e18426086c58d877e87bf22e456043db89860e9425c43d992ba2b0a1ebcef9135e3bea1eac9051216060a1e8c4611656116a1e5c23d02a2085213dc27b08b50f1636286c315a50f0e7a584f31e990c567a18f45062a290456043c199f2343a1ddc5970e350ee63178394876f230456043ad93d60e3a1d0c7f713ce0b6a1cfc3b1090a11621cdcabd0f52167437382fe85f3295c17c4399887e2b421cbcabd14ca18a438a871d0b3a04a41caca65053a0e4e4ce8b7b13410e463098608871f116459d845c871b038407585e487073cb40d88f2e86f72a045514371962a084a19dce69067639aa1b7cef91df626dc4dc818286cf060c3ed88c086bb295c53082e486b328ac5b88a3086ab0d8c598835e86a738ec72841a99d5e06a4758433d9e9e0cf21a8c7e115850d3e16f835e869b2ccc25a43438e3e2af219fc3a509610c2e1858f58867b0c2c7ab430386062b02198c9a9134e2b4a191c6510c5a0b1218dca5d14a62b4a177c7a90f421ebc1778abc84db09b418d43218e4a1c7a18eca8114ba1e9c551431b8fca)) (q (ReplayFast.packedGroup 6 0x60c14a87e911d51bd63948ad28de7398473b406180c21492378c16904211a961ab86a48ddf00fc2ec46ed8536060c3f488688dd70dcc1b046e98e4e14f2373c5a91d921b1476d86db9de23c0a362c49104ea0c2c24d8253067a092a1e5c22107951b0e39381828d6308fc56842af86be0ad415782488d5f0d9459483608ca3194432a817e8d53349469d46a590e2155c431815d06211a664238b731091091e2c582468d2f157c1d046938e4e14e2348c1090acd1a3e055837306c91a361ec81230a39085e1088b09042d1a2e29f81e88d132af431287250a911a1e09481110a910d9e3f080b3908a02cc426429795820a5c14a858f06cd1a160ae868388de0f42340cac10fc229341ef467f82d2116233ec21f045a085233ccabd0c62168c53684c487e729441f98ac08ceb144c07684268ce32b0c2f685fe8bef17dc55e466f8c420c92335cac1149a13e2333c4af09ce2af2331c837105e147232dc0a5015205f2327c9e908b919360bf863903d1192e0ee81db0b89192655e85490a7218942cb829a8c8f2af453285f708660a6c322c6290a91190e0eb85f08c83020c03e85de85170a2c4728324860f063c57e819484d72b041358335060d18fe0b78171040d03e607c80f715a118f65268aba8c77279c12146398cbe19740bf46378cc2116a319c15902f9188604180810bbd187e3e987e70a65183e1c4809f06d518263ca87a70661106e07185e3018217b209cc85f10c604e420d46078cb2195c0bf46058a8207a2301cac3149a1f8429843918cae0e42190cabd0c520c82300c18305361fac43445ff9586147428f87dd0c36060a0a0c51f02820f622fec935126e05fa2fdc7d70a6517e6560858f0a8e03f429645f78b2e1c9c2f9c34316c214e22f8c0ab099517b64d589ad030517ae1d5839d07622b0c51e84b08bcb116c58784628a070e9c28145db8106167c19445d9805a02a40a980288baf0a1c12f45d1822e064a2e7c77f03ae1e7455e45cd958e139c25785cb83ba076c0be412b825614a20c5c18b160e06320dbc1b3036e06022e4c4c30971132e11a822102a2086a1f9c3f309962b0a236c93304f611b456145c78b82091a1bfc37f12222b022e2c2b9057605f22dfc93b127a05fa2dec6cd157516ee49d87f10a6516e673b8e790676397471f8e488b6f2ae4077806701a116d67228e588b67387471945b19be6381a12ccdf31c19091612282588a0b35346b144d59a9a35a224ccd211a6d124e6908d3c84bb0974687416382c633a2247ccd119d1121e6688ce2888f0fec24c8d4e87f709e42498d3884f309e42478d2284f309742438d1084bb095412e8cfa84ab058c12a8ce483c7061c009827903c5058e126816319a5017e0c380a300c6075402f43b98d6e070426a43198cba24dc0cc862d0c2a0c621c1c06d00ca0ee2118c9f113b90476282811c83cb079462f8231088e31da126c1e5049a0fec630431587060c5224ec38309391246248849c8b5f3bdc78445ad9dea3c222d5cef71e0d16a677a8f068b4f3b2c77045a59d963b7a2cdce8d04e516567338e7c8b23399473e458d9cce39ea2c4ce651cf5161671d8e528b07384c71445819c2a38a22bfce151c5515f60f68dfe83d735bc0f5457b9ae207aa2bccd451ab115de6a18d5889fb35146ad426f9a2e34b2005c00b1a0d096e0058d0483cb096c0f28c3c84b730e4628424b9eb6092a129cf5b1ec102860508cec84830284675400b8142002c67841ef84823352050c4fd04a609bc12d80a103de327a27ec24119b1134e1208cd684973d7c125430b9ea20c2a18acf410629127679f831489373cec27e43839e2e0e0a248cf15070509d6788827484e73a7c13942719d3a09c20d4ce9b0352124475441a983523ada0f6cdc103d9099e6de826684cb36e413242599b6a09620f5cd8303d5095e6c08256849f35f412742459af2091224ccd350927347c247cd0d090f33dc12ecce104ab058c667424d98ea08c20b1c44702c6097412a8c9718e609320b1c1631985111e62e83fb987231320fecbcd03f909de5e581fc849709dc125848f1ed5092e1258f7284ef09dc1fd848f1ed10fee1258f7087070e0c79583fb1e410e0e1c18f3484eb09d479483fb1e3d09d61c18f3284e709cc2488eac84e706a475d427184e21244755427183523ae20f6c27104e607b46e842738932377a138c4931bd9099e133827103da373a138c4991bb9099e2498dea84cb099413381ed1b99099e24c8dda84cb124c6f4425984b209940f68dca84cb12646ec42598926379a0f5c1eb04b2134c6c842598936367a12bc27504ae134c6c7425789363672127c273049e134c6c6424f8936366a122c271048a134c6c5424589363662120c24104ce028464d82588483058c66342318462099412b824f193108c60b18cc483fb09142238487048207f4118849c8aeb187c55d43ab875624e456144319e4627a4792442f927a185436c852288471c8c39387290e4a10bc3f581830aaa218c2118430885b0a6c0c1884b026e219204ac96912d610ac42f8095085913367348e6b07fe1332275c15d06650e8e1b984ea850724841b2400180020a0a087c1990746044c08745438a86207c42544b7958e0b2c26184b68ae702dc0e9823702de086a1c8c199072115c60c3807f00bd0dee0c38063059a017a004c00906f5) (ReplayFast.packedGroup 6 0x2a38dcebd07563afa389cc930e26324c08c8c948e272b0c2ba8c9483fb07f455c470f8e1e1c4c56047118e222ae237fc09d047a1c62373c0ab0dd51a560ad86448ba32b042c7890b0825037e06f80db0bbd13d64e489c70305038655d8abd0e4e13d40708538879706cc2e842ab957a165c20f84c50ab60aaa135c09d0795019e033826b030119de432840f053503a663880e918dd0e561ca89a08cd30dcc1b546478fae0f62322c02d0051024e04980bf0bc118ee5618abb0c3614f409485308a572af42cb8692896f0e14490829b0e0e1802256cabb0e4a186c213447193a611c4561442d8a2604842a343d58fe605fa1e2c10d0d39008e055802309d501ce48f81f912320f14295406180e601821cac13d13310b3e26b8055897612e2011c0ab00462c5417d402381ea008c02a8abb147e2b0434789210abe0b3a17dc22102ba0852118c15d02bf11bc22d40f5856602561c284b280ab2af401180ab0ef20acc15c82bb0552092455d8055012a21c42a2870714ca1a3c1b2851909f62b041bf86990e360bec4ea80f508c227a42ab8abd053e21940bc89870a921ca4391891915a503d60b4815f0aae18ea04ac0550ef20ae415d8abb055209241598abd004602ac04a8779056601541548023015610b407a8364812b29943bb8519012a1a3c0f38ac10c8a0f5204ac777157a299449085f7059e180404a855b12fe1cfc1ca40f58712248455e80ab044205741188abb00f6185c39280f5084e0624334846113d212142af8138846308c455d846108de275c561861d095a0a6c0c187dd109219dc13b80690a2512b62af8774885b1de402a82a9157a0dcc1bf8ac10e920f5455d86ff0d110f5614d84b680ab1de455d82b3004602ac02a83651242157c167c647053d08c655d89e90e02191a0e8ce371c9e3984373405582ba2af43bc82b905760aa412482b300460dcc1bf8ac100aa074443885570e5a11844f4886314ca18c428c84fb0d3a24cc0bc80af0d7a1a640ba89d9150608c454441d18efa1de4154837f06e6057455d82b3157a008c256846113d20f543228a6480ab1df41b98ac10ef20aa41bf835706ee0db411080ab02ba085455d82b3047e08b40e882cf10e21554396846113d211fc0cf886515a2064c3fd80430b8a00bc192805506590b3e1bf8373095a11844f4819f031e17dc01a82cf169610b2256cac108de2b0c27c89d3095907463bc82b30046074434a871e8efb2aec01187778eee2af23bcc0230ef11dee49985188ef32aec055836106ea0dfc1b98ac102ba116c2378ac30fc2274c42686468eef2994012405b80b6213238dc8710e35139627284b88eeb03ac3ae87408ee7119c56846f1846a1bc23aec0e501e617823adca3f0a8d1aae355869e8ea33bcc2d786c50e973c0c78283171dc63bb2075c0eb01c217823a4cabb0e4e163c3a047459c9239747394741957614f45ab854687772af414d843307751cfe2ce84c483cb312c0f24277806a03320fec277006a07f239ecdf71c150ce60a8873881eb2aec392861701ea14f2033cac100ce0ce4181473b99e606ec67a434b9cd20d2c7354739830206dc01883068e6f3b5c776473595762b04076858f08391cce67986bf19e91cc668e8d248d472af43128549024a1a8a322c0ed0c891bfe0118abd14c90f561bf837315820a6c0c186ff0abe2192167cac10536060c37f8868855f39a41ea8e6a81db03f4076852c81e30edc07883de852f1f5429941d1957a008c0558a6703a20a5c55d41d186ca0d8449082b90576092416782af0b462aec29c872703061bb43f488eb11ee27944ef897f0a3228d455e8a3903a22b4a14bc37315822af45338a3f0d120a5a397c1d303aa05f2396c46f15861f844e980b28e3f2474438855710c51c762aa88628d2b1a54167471b8a8a275c34c47198442054410a471786221a7238accf30d6e33d2389cdaf04da36c2388ce9106fe3a4a387cdaf0fc636c214bc37306fe0a5a385c7e112cd1a96111821f15a1182e3058522855f299c2d182cf021a14e2011c70b158e02ac0118385055d008e56381e103be008c05585c509660d8449086a48e1702ac27547079242155414f46e78b2a16e42cd8e890b4a09c437346f581060c92324c7230de9008e0558023070a0acc1af4023804602ac27544b7830610ec3ed805b9692212a011cac70156077c0f081d715762af402d80230b8a12cc1b0837306fe12dc1f9854b14de279c32444b7958207840ef85c5157612dc0ae83108c932af438084330c91191632285388e0324842af88628dff1f6c09d83b6896f24841c4855f10c60a6c2c784170a59008e56381d7157a2aec0f081df0d12189453784350abe008c2e2815d08b611bc37f4023958e02ac56084b706e62b0c01183608dff2aec56187e10c361bfc0ae83108dff2b0c34e81270a2205744e9845a80b72b1c0f081df0156016c49085c506bd1916560858f01ce14b202dcac71576075c0f081df015605a42e2867d08b2116c259836113d2122c23f805b07020dcc5688ac109ae17dc2a5860107e612ec56189d30fc2013630d89ad0a21009655e87250c89008e0eb8abd1576069c392861b044214f403480d1019a009401182a50492013418246fd8b1605fa37dc069019903d603480cc81df31c463780ef01ea060237cc52302fd1bde0918426852b))) (q (q (ReplayFast.packedGroup 6 0x18c42cb853690b718ac217403d865e00f419244f189c613c428b4859853e155c3004857958e28fc443851890ab0acc246838e89bf137c72a47319aaa134427487308f1308541b8878890a70a6c21d85450d31214623a815d08b51e5e3cb8af30de1103e2af87a1081d21266a98d1b093121064cc8b85133510167718404907f2aec2c586dd0a251c062ac8700907b1b6436e817e87c7385c1f18e18907318bc291451585c6145241bc08107120c9236bcd75045235ca050c6d7014220d467340a18142340241accf319ea2c4c66f48339c5e0b8c716482f957628f4289482d8b7e1be2415c2d30dd520a6561861d0fc217be2888b8507b104162f785f50305037606e810502fd026604c809a8a3f2b0c2988b750a3d209e2e085c302fd06e60dc81b515a120964108360903705a410d4807999a123c67e8cff0e76337c24347d3815608841b8c37104291f1653784e313311e7e55e8a650d9a009436185488f07157c380477b8e4e1c9425b470f847608d429c47079ce639d426f8e550b691c063d482428c3302ac38f4579958628ec2f686d30fa618643c1450d948a143227ec57909fa351c6a48d3f1a662c64698466f87d612ba304cac3147a0f62287cac709622dbc287441b8c12106a2d3cac306622b4c522853080e7155403944d389ce19ba139c4d30b4d099613985a6849f093c13242418482340236bc0a11a05169e3e285a684cf1f1476e41ed84ce1c3c0f68e008d8b099c6fe46b984ce37ea05cc0b9100d133619d8ac1055e1af435c84cc845308a455c416780ee059a037c06f0d891b4e3cf8ac28bf317e455d452f903a14ba181c303158d199e3bd8ac68b8f0e1438045bb870a1c1a145c4f1051510de36a8ac70dae1b1c3334425912616ea13fc6d30b16171a0f1c27f1585026e00681e2807700ec04d42698a82109208fcef91df6047c21b4001874e0b2413480008a5b14b45604695814e1a5240cc1d501720b842b846e18dc22af22c9c6d10c22195c29145878da6164c2c385c6891f111c247481784761e7410a45378a6e2af240ac6d50961204e12f817c90232b1c1f58250901f1844289480d958e221c531830284e33a2413848038abe1a6a0b3c803158500fe0b3803f0051202e3cd8138901318ac4004807817605f2402ca3f0a31200e2f6861b0a61200630a8522815b02b455c45a589a6169204dc09b02a619123ffc25504ba0f0439d8cde8f8f39cc0d4c7c71d0e06a23c8c79104e91ff670b8b2d1c3112d65638251166e12d23fcc55f10c50fce1f98aba82b7055c0ad817c81a7034c55c47f5957a34c42748d3b1aa103a655c8c4b01d11a8631389e70d3a2d9c350477388d61dca268cd5709a234c469d43db8596139c1ed421984322bcc10847f18bda26823f7c3b30bad19560be83f1005110de21b8ad0884b195428041f1957a13bc0f843999df23bec21283988e87351c3a18d48838f08840c741c38386071c56847ed80fa149204cc099013605f23f4c7c51db51f9e3c387e5939e146a3f1c921065d1f7e3fd85688fb70cac5908328822b044c08a85308fab020419547d3958628ec49987d28f5f1ebc55c47cb88ea1f2a3e9c53116b214723e8c6e314ca28ca3e7c90b0bda1f36001834503011f2e019818c8f9328fc2894647958605fc2df86468f1308ec2a442d785ae2aea2bacabb022a044c2898a3d158511e63c28789031d0b5e36a8478823304642ba8ac283b30dcc16b86ae8287213405981430305052e0a581d915791e66532851485f702ac17d46ab8f321aaa3a8cac703ae0a1238dc2c701560e1433441c199e633d40e081c903011c4e0c68047031d1c462f18b510bcd19662af85e2867f2b1c261833e849b056c0c640e983ca09340748c5a8c0b170c32c855b0c090f564f382a707aa0b6a362c5bf0bf510c636284310ea11b1656184311de616bc3c886c483a310c4388871b1c4e38e471081d08b3710c436244d38e22166a0d4c7110351111e38984d2848b1c3c12242658e1e09920fec71303fa111c6b442678e1e099a2bec70f0af90906389824083df1c4c0f7416383fa1c4c0b140a18e2602821fdc71303fa0fea12ec71303fa097212ac71303fa0952126c71303fa09320f2c71303fa079213cc71303fa09e469e426f801609ba248c43109210c562188314893b10c424e4275886209d22d3c71b0b4d169638d85a484e31c4413842738e223a3c13947c78e363b1a3e2c71b1d9109b63f1826d15811f0e0978528850f05f4103828706491f06560817f0f6a1f541ef417182de05c40be47bf89a2346c69247438e8e1d0c0c147bd870a0d7a3ddc1830bda1fac4cf47b9844205740c647b793d21162069c0d315ca0342297c7f3052d14b62978b730a591ed6446888f02fd1dee532830394761dea152cac1058e0a9418147b3891a05ac22c47b18abe279c42f47af80d22aea250c37309411eae55e8a650c6215223d2cac106e60c0a3d1cac11c820cec3a2479f926617b428f479782d21e4e11a82188f233c0c1eb47838fbe060a27acef909ea3bea3bec47502ba1de622d8b3f08b914de29b8b6909891dd6490828306d202942e246e18f3a1b8439f46cf903a207c0bf414b8d9e2aea0a4c14902962682394cab905ba2cd432d85088e3f0aa41ba82f185e20d8a12dc7851575002e389825b00161cec66f400b8482) (ReplayFast.packedGroup 6 0x23fe335889090eb09fc2c3808308530a6c43488750ff60bd4192852d124224142148862857b0af404a48778ada3542216cabb027e136421688fe8f7b21dc3de80889363383c71288d31c9a39842ca81d10b4a382c2d48df70b36093c7818d671de21fd43f48d2504e2235473b8cfd099a33d2220c3c1088233d24abcc7118de255c07749af8b1e242c29647458b060d4c6988d3f157a13a46aa8ecf15863b8c72a8d250fea35b412b86b91c1e38944698e4d1cc216542d289391ace3be477d824f1372110c6fb87cd1c1639dc71082710e8911de23b84bf135d08f611e821a935f0ddc11381c4934b167413f49a38bee00940c140bd96a202f24ceca6f14ca266e56382df1109263e041832a812302fc048869c8adb13a46994441999a15b221ecef91df60dbc2218441087926361838981149a2b0a4c3c00502092606183819502320f624bfc219042a029c12441458fd605144d1414f93561fac4d1412b829e04aa027cac705be22b42e681dd009d236656381d711091eee0438079010a1eea3a2c3c311b21d140d4497180560332448c389112124960da89249247099c77844238c92246421146c98d92248a4b7c7f30f610cce1f8833292d302ac19943499cd239ac1a0c34106922b42498ce03099e24c2044c2c701120cba472c1ad19bd05160a288e48adb0f043ff856d19e5259605888c892c708b456849619ad6095a4afccfd11a9055e0ab86d69117081c445495d877233d24adce2111b1256601981c692af069c08249559352269c3d0855f0bc6038c4a9c1f90bd918a616f80948a4f18a44d6861b0e4a149a4a8c0b10fd9253e1e08d26843b014419287fb043925363d0880292970f0424c4949893209124a3ce5d128b388446c8e4891d328ec474493f8aa61a7249cce551a7e1cc46b582570d7234ec6a885811c1e359c712824f11a637dc2c289319c160742497cd67049d24b61e08d271a7524ae05c821a925304640ca49278b521fa436dc6db0b3522663f08a3b01e11c1e7258e5d0e0e22647394925844a063a23cc7810f0e11e456981bf0371248e317880083d3209c0bf855b03d1236e2a3853d0452236a201c7810a8d04ae0ed812a8543100c150491b82fe167e2cf827e922f209c07149158b6216ca489c2df004504de09d8137076d03b655d858f01da1d02483c6c90d9605fa481c8f30a5921fe1c0887e902b2b1c51f881488bf2aec526845e8407351c1018d4891ff17e40c148fd8bf204fc0c148fb8c56148a27fc1ff0306154c27f48f9816e2322142c2df050923be5b088ee91ef1b3455d40d9949a03622ebcac709c6175c12484ae91eb247c48c833091e30d2c0c083459cd20d1473548ef80f2021447047cd9cd239ac1a587cd055d23b603b807b11c123a63f083de8da72b0c03b807b0c361b4a3ecc7d90fe614ca35bc6b70d41239609e886891c71adc35f818291c317b44d183930fd618a40c148d1812202fc34f43c58c520e4a092c12507891ef649086208dbb0b8c3de46d991a2060a26cc6d90dba1f0202ac4d900a9237e08987b891bb26cc4da8ad291b704640c9485985362162190c59d064121a64328b4b10d122d6116821491330cec71f4833815e1a7224dc9b307e90cf624d833c897712ec25f8ad088630b7c07a43c3878610c23ffc8b511321ffa0e8c833078607422cdc3c30b3516ce41985b283fb226445a81fc8b0b20cc2c2435390660d4a0b1c89902c50fee44c88b507f5097644c88b504b9095644c825483cb22640f243c1916a0f0213cc8b5113209e2137c8b504dd002e45a800b1a2e34ba185c3c306150cf61e1833c91b320cc71b48d7916a345246ac8b51a25234e4198e3891a31fac3008b4b10c91bb648e85550dd9233e48e855b10bd233656384bb09ae152a20ac7f713450a8620a82a105c90946563854b162e09421b4c36115ee0da2361c7250d8514a6089852891930e241a748c58e5e17c2461c1190a3d23061588aba917f28f455d48bd8c2a182245dc55f01c604e22a6c54d0d1522e624c84d589aa093a45bcac7147a20521f2c3f307ca1f8428e472b8ffa380a1e1c3c31e9629bc7a643c387862af2268cd4109a11bde31c87a10efd04a609486f684071cac1018abc8257044c09548b59a12052c68548b388ea17923dfcabd1a6634fc3df48b1958e130c1698250915f02ac1ba8360915b2b1c16f84e7110922ae56382d3067d22165638885095d22a63f588a88c67140c22d45058fd23bc2166c1610c650916282824480bf01fc166805e9153157443248a58fd62192450c32d15de0cba100cd470402352211bc23702ba088404e821a913f0464298489d88e2117244dc2ed06bd03a60748899986a02b461b48499a4e34ec42448978d72383a44ac4391099224e1b98891813e0d92445c17d00fe0c92442cb3d07f1220e1d286849103057423a845c90ff0db41b14679957a1ea433c424d805a093243ec0350066212a43dc24f1aa2359a193c325165e0c9a43cc11903191b5e097810e849f1b5c12742458dae091212bc6d704ad15ee36b857a83d71b5c0f5428985120c3a43bc2c7064a0ca41c380888593044434e427d859209f412f487586560ca449087fb10d110c677182671de210c42d78ed70b363b3c1eb8f02842308d410844c1897a13040dc41c9806207240e3487389820712437cabd0f52)) (q (ReplayFast.packedGroup 6 0x10dc18c89210abe0b6c3f987eb0b8e12dc02586a10b16030a08ac6390abe1e84153804a82070b7c259892109ce20ac32d80ad03b6188425c82f50651032e16f87d30f42280c55d40918b1621d2044c933124212dc2e389ad0c4e157c3d0831d13421a741fb8a530d66277c4b340818ff61fdc41b404b904e18e40bf840f0a9a012614d86d880132ae455d80f90fa60b7c31e80090b1e261c43b855f0f42280c02488770b1e0b7c3e98437090211ec24189e91042115422582b90576192c11385cd09ca0bf425e82f5010224841ad83810eba2b44383804b01a502062c784a1015a196c07187c3123a247c08c8575114210743c387fb05422192024c4b305e2248405680e28013002455d89e90195002607c87d30906120423d82df0c7a1f844f480490abe0b7c32584e505720aec2e6845510421f4c21b848309ce18f43f089e900120b7c32584e505720aec2e6844b08aa20843e984370906120423d84e713d2248404082f511261284056865b0f422474044832b0ff6020c33b806b048e18e2040c9210c96120423d82df0c7a024443b808111fe0ddc1d187af118e25443ea81bd03e1024649082b905be0aec2e6864b08aa20843e984e70c7a1f844f487a1123a10441f289330632222c19288270f86020c08a85e912fa0242004c86305b60a6c3fd861b0f42103c004812504660bd421383290e9e1882004c82110c60a6c30d82db0ff6192c16f84e70fc21e8420781250cbe1974119810306b60bdc2b885c50dae1f0c03787a110c621b450a893b0b7e00242c5816c8207134c1f2882680931fbc25989210abe0b6c09c881d009220743d0855f0fc20584054845b10560bc4238846f09f2162c36786390c2a040c16840498092056432d817d10560bc40ee84250ae101263fd87d305be12cc1c487a10abe2484273845b08e60b2441580ad0cb618842ef81db025e07c40fa88e700921ef2164c47305be1fec3e984b30f42157c49082c90f42139c32e8639104e061c2c5827f0c4205f429685db03b604bc19381f08593103c34f80ab05e2244409b833702cd04e63d0855f1242171c09c829b0c6e186c238846f05910cbe3fd88cb065d136e1c487d4884b1ebc27c4337815e060a193c341009207d2081c10307b10b26288812705910bde3d7841c846710942cf8638812302442f6416d82321e84340852d083a15d4487812502da1e04150887515a6219431c84db132d06f6119834081f32ae455e89e91576032e16f89ff13f60c641f289a5048502261b9822705be138c193832f007a0224041833705ea0cd417b82250bd203e425c80cb008600c40c981bd030104ee09d8909030607e404b89cb0d31280e526858f130e23fc29680e701f6157c2f485e1015a0a0a500c9fd01c602b4415480b8c4a202c098863893ff0b7c52687e105f60574055823b12d2052c0ef81e100461714178845b0462261c238858b0abe041c36749038b1e240a4fec41701d614b24fdc79b104212cc49083890abe27d42ce85c10bbd27d62af881d13e9050e0788143076d27e60f081df0b8927de30a86ce92a30ae44a885c48c4b1e6c431880b053618dc237862493eb1b3c31c840093e7055417d8309035619124f8c5ed0a3d08f614d86010aaa0a7a04ec09d047927b64e589a70a39278e15488b28c1f0b4c1b9860f08a2139c16983730712183c3ea864b05ea12e22acc7a10ab11f4e0ae87d293c311c44eb48738aae2192113c22710e5277e4e782e4820f100430a810707b1277618c817e8df318e437c49db88e211d4237851d07b2048c0a149d9800e2b4a43cc8790a45189631283f70d3a049c28f49b786a61d6c4db47d589ce1f524ebc17f0bfa18541ec49d3834a08840c748ef8492088410d45678d8e1b0c2b344938926093a121c63902fe15743cd8242882b18c41ca425394c61052125c2530495236e31888da8f7723bc3dd49c98ac219124e3c0b90add23464688182938b31c40828c6e847b08840a8823c93871d6425649c183ca121a4dfce0f137b38943ad494985be25223c9c1510f2526be41082f092bb2aec36880d89293138c25748e99576346c274894891b729b43fb88408dd3163c37448d79cc639da46ac95d19e5234e0ad821491330f043ecccf311c633d22bdc385069d02660098015013107b62bd81ec83d707ac0f6457d8af615f2185c1eb0af9094e18582528b0b234c2c247a391a6393a3adc8d31c99090612088d68143028446b42579ada095a3a0ccff11a913ce53784f3157901a655d852506f601a43ad8ac089b32db426c40ed81da2b02383c74111b519be3378ac68b9f052c2e746df935e2b02364c8e915810f9649a87d8875f2264560423783ae08da1a8c47107c9059e23a847108de0d44186406f80f6059a035c06b00dd04ae1d7812a84fb24dc364426184c209f2302c81f0c090e4636f89370c5e0e4208dc1190235037638387a2811f023c06e498786e619aa48dc0e30535224e16988928d23233c48d454f8a9e1a2a077cc7118de261c077410d821a1a4246ec8dd1df5036606c8aba90ef0b7c44848499aa21352127c877109107f60fe824e9377130c25a49b78b1239842d28e7704e2249e7718ac31d9a0f5c49346db8b521b6a4dac3c1092515662ac869a8a6f2af453685a30f5218c429b419183262b940c84807900e23524d9c83b10d1) (q (ReplayFast.packedGroup 6 0x11bc0ae8043111e013c4468639157a1b8c1718b810f3627bc55d855f08020b4434f81e90c6a2ae40878221015600d42e283070f7201841dc81190dd103e644787b50b7e2022027c043009e03e451282ed0296138c083cb3f095d03e60278abd158e1b3455d404f967e2af455c8043009e0bb415e80ab13de057417d84eb04762aec0f081df0b8a03e4118845b0fde12cc46487e1149a11c41248921030a157c16d80df025a041c0bf4247825a05fa027cb3f00862b1c55c82e3110e091c561823105f62aec410823b009d091e59f8043158e2ae417188870fc222344478b8102ba0bec11d8abb009e208440f81dd046227820edcd250fe9013e4f78abd03b61dec3d540438086013c5638abd11ee19e2119c2070fd9089e371851882f326841ca86870305010e0218ab882eb18042ab829e808727a40278043157a2b1c3718a65157628fc28c894112860e6c121412f8e3e0aa405280a90c65010e55e804f158e04bc53289e911ee2aec0218a3f044e06c2021cdef157a2b1c0ae80ab11ee199c561846f1d9e299431882210f120bec11d82ff01ca25a46af8f0b1dc63cdc72a8ccd03de337c6738d310142002c55d8d1b147e13a43bb8d2909f614642bb83e31a7e0eac13d830b1aaa0f4441082bb12c2380c42c84b70d7210cc2c181791c1e39fc01184a11c4a081c71f858500861d143dc895f006a1ccc34c836f02ea26c2113c3ab0a3107d615c83a708b507c669888e9157904be59f81b1157204bc0278abd08de2b0c56388f70ccd04be785815d167e116c0278ccd03de028415d8abb1a3634a40978abd158e23dc333412f825e357c6f78d31199a07bc050800b157a13a42bb830b009e2b1c0ae88f705f608ec59f848303ba133c7018f3719be339c73f8023040e07c43a080e9090d076e20882ff081a1bd2097cabb13d204bc3c18abc825f076c59f8ac308de013c24189e90cc2077455e8ac70dc604ba0f8cac3062e3b3c55e84e91a62044c1fa84051272346c69241db809e2af456386e30ccd06c6154885082b3165c1a1413198b61102004c00915710496124809c822b0ae409d4009809e06b40048ac308de0e942f282b90576092411080ab103503e656183a5046102fe05f81b081231afc34e4081853621ca027c00915860e94027823105760ae40ae813b1571013e55c82df009e2cac314404f8196002456183a5157627a421b804f07e628fc128854b157a13cc4fd844f0e4e10cc08a404f80122b0c1d2846f157610dc4f480f909ce013c04f80810c1e076c46486df104221a4092829a809f2aec1d2843708de27a42af87a1024a013c41081dd0c6e12cc0b08159054e248436782db030e1fec409404f8f42157c4f481f50f42157c27383a513d2115415c82bb009e192c1ed84b9012204c434d86350a52196c2e2807f0ae21ebc2968429121607c420b41f58966248450084b681f32aec1d2843708de27a455e89fb01f104963d0855f1576049420786b70cc218dc38382b90576013c2c5813083e3248419541318cbe18e414e852e822b269443487f3022903e655e879b074a157c4d2878301f218dc31c82b9057604c4432887110d6268c4ce824883bb208422d412f957a1ea42af80f9130a262434483bb10c903e655e89a50f3617dc297811480130024097800903ba03e2097cab908a20efc1de848d13d2196c4f981f1077e0ef455d87e1074a0eac526806f025d07c61df83bd0cb620ac55d83ab157a1f841d28a4d00de0bc41a7891112422694078823d06321b3a0eecab90c85076e16f84da837b171432d857081f32ae4004848501f22af44f488da81f3002424289e31bde34c466681ef0142002c55e8abb09d215dc68d8d291a7e35542be8f0b07ae12342678ee31c061cec0aa8e7f0fc227a416f81bd157a2aec07c8008837b1794259847108de0e247668c5b03ca123c4af8d25037a357c17d8221015624e40cf82f11e7224444998167006a26320dec7e1149a013455e86c7134a1e742fb84b702db207440f89d6827709244b440f990420f942258155035a0bec4d2831902fe18e44138501006a274a004c00901f20e9422883bf077a0eac4f48abb149a1f84037812f157104e63fd8083065104be16f87d30cb612cc18c87a110560bc43358a030b161b3c25b40f9967e11242298451077e0ef44f48abd07562aec55c8a4d12ca1ea416f86310cb612cc41582f112421e0c27c855f0a5e1eec075858b0d3a18e447180f8820716742ef40f9861200b40e340cb923a1a5a061ca4d120502263fb891d0f61012e26a856d03f9002655c800901f20b7c31e89e90fa603d408182df0fa627a441083e50096032c1b9887715760c642af87a1104e038c490868e80970ae416f82bb0b9a24cc273864b097203d441083e50fa618f43f080890186172455d831900de08f4025891d0121030e2af87d315760b7c07a882107ca0c6421b80c311fe162c02540c3863220841f282a905be18f4025858b06320f9441386810a5a243c06187a109ce1fec465832f09a60c9448f884f010609fc2f48639081e04ea061c86510d60a6c06186a0820712cc49083890abe1e8416d83a10ff6097c08189fd15760b7c07a84b312420e242af82db0fe61f4c273863d0632209c09786cf0b16261c34082f1121e02a432d85cd02b2076c499831d08b612e44aa8350825f) (ReplayFast.packedGroup 6 0x27a405d8abd020e2b1c4478a65157628fc3718933016a1dbc3ac877104fa13dc3da86cf025a2382083cac315722af405d8ac70dc62aec51f803d090a041c08a82e3111e221c72a8ecf021e02d43ac84f70ec21dc43b78b0f08de123411080ab025e1b3c41c8119034a064a097cabd0dc61ddc14d8a7f15020b8c53289e9096e08f436c835f1232153422887b5070618bc41c85490232126c324412d8aa21a2a087cab9157a2aec2748d31199a07bc0508d1b1a5234fc6aa800b0aee37bc2be848d1c06133c2c1873b158e2c3c371848514ca03a4247895f1a4a1fd412b86b91c1e38942c28f0b1dc63cdc4f4879d0eee2aec2fb846f075607741dd84b7021d045655e803d091a2b1c4f480bb0dc629945878303158611bc08a8abd158e1b8c55d8a65147e14641d581dd128625043fb8690822b39544f4803d0e7602ec083848d090a3b8c55e8ac714ca2aec51f86e30a320eac5878303158611bc0ee827b05763b3c27d84e91a6233340f780a11a3634a469f8d55001615dc6f7857d1c06133c2c18f0b1e6e1d643b084f70eee0a6c07484b7091e257c69287f504ae1ae47078e250b0a2ae4110810f040e044c0d28192821f11bc73f82210d1e0f2c00c8e3f11e21d6c2c48e610b4a39dc13887e91de216bc2cd8f031df625ac4344107957a2aec5638a3f13d202ec371803d090a2c3c23a8a65055211b428c82e3111e2234083812f1571041e56188ed0c7209f455c82a9157a12cc36784b70f3a14aa00dc22112d202ac0a587888033006c00c401d8576045200cc019003a1ce207cce250b0902ee01e81ad05f62ae2040c0ab0e31010e6f784cf1bee38942c28930807b00f455e80430d8e2aea027c7e11089010e01e815d029625a455c403d807a2af44f58782807b00f4021804f0cbe19743da8ac705da27ac55e86310ea602ec31c8135025a1f140408ac708de0e9444289f90c6d02065618abb0c6227ac31c8135025a267c52689ad09ee020205dcac7157a1e6c318818701b6131453780bb158e11442e281df095d02ee47c80bb069e24842af80de8177083c05d866e8103197c32e87b5158e0bb44f586390bfa04cc096899f0bda020407a8ab881bb131407c854880931c543998048807b2af43d4803c816f380c2678914807b037402182ed007a0aa44578ab8807b39fc0838f39157a2aec2748d31199a07bc0508d1b1a5234fc6aa800b0aee357c4b081ed01ba010c176815d009e337c6738def0d7200f405b810f05660532087c2ed13d62af431888f91042114415c82bb021e09242578a6f027500f662d867903ca395424387411a4a1fd44978df7088a3c2c0ba838511062b0c766803c82eb357c55e8abb09d234c466681ef0142346c6948d3f1aaa258435c800b0aee07b4708857f0b0a39fc70184cf1c16256c3d18e610b2a16e413882651e16249c23783a508b60aec08a8ab8829b0e2c44d413b8bba1312087cabb02ba2af4318813b158629343f0814d0bee043a0a6cabd0c6213142a4802501ca10cc0ba413b957a11bc1d281f508b60aec124899d098a152401280e510b1043e3d8823d130601ba01ec3d7157a2aec2748d311a7e35544b086b91a3627ac3188ee30e8234943fa892f1bee1114708857f0b0a04ec2798e5515762af43fe82bf03a20c9401e8259010607c41a1810f078104ee55e8abb09d234c469f8d5512c21ae468d8d250fea24bc6fb84451c2215fc2c283d71caa18c477184c50a92009442080e507c6074412c87eb113207c2087c72711a9041e55e87a915762af402787ab0e46010c06e8a1713d618c451089a1029a0e543cf8a1f02ba155c34e80af0d7a159421c8167020e0ae415d813b1571041e22d84ab12d22ae207cc0e502f1037606e86191571037602182e301ba03d455c40dd80862b1c44789e91e16221c72a8abd009e299479b80f9099e380c6f78043158e27a478588871caa2af40278a651e6e18c450d839501ba08ec17d8ab881f30ff414e80f904760bec55c40f9903e133c7018def15762af43d580dd086622a206ecabd157613a46988ccd03de028468d8d291a7e355400585771abe25840f685830d72383c71285851cfe18c466f8ce70f3e1ccc4af8d250fea24bc6fb8e0b12b61e8c73085950b7209c413283c3035203742d985b103e20f040748486809f120c07c804304fe013c55e810f13de138c2af82ed0f362cfc083814b045e157c176879b0ea6138c4a4856303c2077c1f985c509ee1fbc4e380df05b627d4405422f880225240f081df0b8a1fbc2eb89c7030a037c12382da821f03e4021827f05da138c08381e103be171447c40f9957a010c4f7804f04fe28842418b3f04a2285c5c08a250f3603e42af8ab90156043c225856f083e1892087c9ef0086223c446827f1442287c2418abd009e2cfc12886390abe10040f487b5157200d4512879b104e1dfc11481850d3e057450b86a3170213c4176845b031e063415c8119049212e455d810f077614ac3f083ed10d2238c09e853081f32af4021804f13de223c446827f1442287c2418b3f04a20574240847b144a2e0444384f10c72285c176879b016e0e2447c836505720aec12484b900b22aec08780f90aba2ae4110836d094608bc56880570ad61f7c04186930ced09fe55e804313de013c563888f111a18e43c14251911e27d2087c8211586))))) (q (q (q (ReplayFast.packedGroup 6 0x3d41df83bd07620e94490856f028e0d9207dc29f10da0a6c07380e308321e543d38663121e0cc2073c0fb01ce0b220a3c21d08ae113406280c7051e1c4c0c6811d023503ce56187e11476166c119855b0ae22af42928083103e2b0c3f084eb0f3a170c29c86410bd2074448f814701e602cc4e78649157514b61d28ac306322aea263c5250ae22af4317879d098d0e8e25484ab077e0ef432d83a3074a2b0c275836106fe0dcc36487af0a4a020c03f843e87b328ec3e8807f15790e8e1df83bd0cb612a41d183bf077a05f40c2865b074a2b0c3f08a3b076212ac1d5888f144a1ed40ba888d142e082c178834f0e3e0dfc49082cd0c8a13ac2b0829f0a5a20ec0fd83d88a5b19142b0829f10da061456187e1147621140b389cf0c9e07ec22082db063a147c14d833112f2106c3ca882d01d61d3c22f43a386c20dd41bf83a515861f8429683bd059a0dcc1bf83a515861f8451d80f107560e8c4ed83bf077a196c2548abb00de042422e883b13d2171c1af452d90960e94561837f06e61f8451d80f107562aec037829a85832b0c4e885450af1090649082c105b5048e1208cf3014207bc6668b1119e902ce059812282130dd4084436786ce2b0a0b6c16d1585012e0258aba88a3019422841fd849e07f212ec6e50a59093e12e824e86d701941b54233801a08ca2b3c56715750b5e410835e84b7096c16b42f388de0bca1f6c93507d90db6171836c8b3727b4561404d809a2b0a24ac949158d030e0618ac086b327a424a434d958e0d3425742e786b22b1a051c2e703c2028c030435193aa0d4215ac2b50ddd04d64468134850722242cf41d186f20a0a010c1d1100d007e010801f0381151e071875d0eaa1d942a345998e5e1bc223dc61108f51656150806888c71164585846288832b0c4d68441134115d65618933147a19c221ac4f3086904ce0998ac68adb208425e456b846a1b9c05582211036159615c82bb0e5d15462e2882a8a5f018c45f85c51056145a296cabb147a10bc30a8703084d146e397850a860b09b418244fb859a12f2272c47512b1136e36a8a3d0a31089e5638a65044d0b5e3d782d689a72b1c16f88d8865f0cbc55d44bd88e2116a258c3bd077e12ac19944a38d9a2aea24dc7fb0fee0ca2249c9e71081120655d847b8f0a117a236ce750351117e3e48aba88ab187430443678a3e1474238819281a70d9c0c1409980c6034a03ec07d0131064e08c861d0325114e36a817f0b7e185437c44518c5a1be2094c6750252060a1c6c46f11bd085e1f8821703c20e321dbcd250f7e3504398438d8442234a1a0c9e711b509e608c8229006a19cc0c6424f81d2111c673895f1a4e09e41278aba85e711c416c422f82aa11bc0fa413985ca2252084c91106e6050a07fc2df09660e244908155073e14bc08a8ac30fc20bcc05586eb05e2244427c80f1068211c422e85e50c9e129409c85310726046408480ff032212dc36781a1030e17641f54139935a17b4117829b0aaa0b2409c886086832b0c3f083d90a3a0c342f6853f06d22aea179c44b05be12cc1c4838712422b0c3f0815513da0d041d182f1015a02a405283eb0bca116423880090a3a0bcc4d483b70a5a10e43ca838d0bda08bc2aa85e2868324041a0890913b1112e0aa847f089311a422e4445840e12ca1b4c6150df9048e1ec851d024610ea021ce030d8a010a058c2e306da0da415c80b0888304242984429858e22421fdc82103ba0ea41a1404b87f6012a20fc8dd1df1101648e859911d510061d583a50a310fd61ce848508c102de6f780b686f30de455c43ed8fe617ea1f2cac70dc61e621e0c65b06e60b1c1b04395829608442de8abc86570cac490885e871729942cb872087072aec51e853c86db0e241b24337866e2b0a027c9d1009d0dae14e883886b70d4c2c441e383c6060a1a8c78b04f50d0e32d8360865f162c22f42f5845a1ac20b5c34306a20cbc17a8855075205ac10342f5958e2b0c51d82f515750d461a182b3091a1ecc22c8165040d0d0e55c82b301290cde52682f4865f0b7c07a8ab8864f1a9410d42ff8c2e159a17ec62f0b250bde4e8861d05b10bd656189d110510bb656386d5147e04ca168c5e301c608ba164c5e716aa178215fcac313a2184c49e82d8857b05a4232427b921e09ea13fc1a9128e39ca13dca7f146e146a12cc6d1101d09467858274848f1384568422f934e26a44a941f1949a275a0e8c48f0a0e257a0d6c6230c1505e61c2836a82eb0b8c04a414d90e216ea09dcd1b1a4a124c55d4135928214ba099c4fb171212c2097cac7126602d2096cd5104ad043e35c89be8087383c72a8042820f17cc55e40bb86da0e041b2403d820e002401e80bb021e11bc238844b15722aec176848d13d212cc1c482ed0966248456187e1149a013455e86c70f3a17dc11e816d0abe037a087c0bb007a041c004812d157200f45878107074a077422d8abd157627a405d86c700120bb4245847f03ea0aec3ce85f7021d04b655c8abb158629343f08485091a2af436382ed13d204b41d58451077a0efc3dd806f096624843ce85f7047a25940c1855501be0c64367412d961e116c15c82bb0156088412481ad1035043e55e810f049212dc4ce8024822b278c38f83bd077e196a087c477074a02ac124822106ca0b3c10d836d12c5041e08a803d090a) (ReplayFast.packedGroup 6 0xba21a6c70115790ca63f089d10b1e228c2f68545061908be117861d157205a40558395105d08be19a89d1126628f430e87e112ce0cdc17183290bda0554179822f05320fec55c43358c322ae2194c61d0f0a28f436a867484032b1c49988b6800713a43a18abd000608040c041f38aa61ab414840418bee00941dd86d8807300e402081f28447092425c41db83ae2aec68d81da838b088c0e2428185020cd419442a595820dcc152434384761e6c10a433f88e227a4230431f87ce1182158c31f05610ce655e8d3109d222e218fc2b30ebe1db403e85c10abe170c0568ab9094224841ea431d958e0b4c5638249067d0496092803b857600ea17ec821073d08ce4e88232859300140db41d983b22b1a158c0ad05e20dcc55c40f388de0fd203ec0ad00fa03cc0eb84cb1571097e23f848b15a1066e438829e8243045c23089e9133103ce55c8abd0242097c056807d04c6066c2e082df017608840798ac10ece1d5c3af876d02ba0ac441082b90492206c116823f157a2aec2fb82c905be0e9423b88cd15a211fc23042c9958609f45268827095a1fcc14d89e710d10ac616f8abd02ba0d7c3278abb0bee0ac455d827d149a1b3c25684b685632b0c1d28230833717042e1807d015a057415d85d90c9e15bc2b082db0fe605fc158819b15750ac61d585e484bf11bc561847308d203cc560812100fa1d9c056875f0eda170c2e08ab90bfa0b7c11080bb04be113415c82bb0492206c257822d0161098e159857a84bf0b7c23a846f15861f842388abd06c20de455d85f704fa293436780b283b30ec415c82bb04921252079c07d059604843b38757015a1d7c0ae80f306e62ae2079c5c30b8203cc1b083651572208415c82bb04420534124881b115608b456185fd03b222ac56182cb09e6138426b831f06f620441f984c107ce2aec070819313e107661c383f9069a2aec1f984c1089a17dc0c985ed0a3d048655c80ad02422b0403e82cb0ece1d7c07a84a110562484410814d15762af4532877713460eec3f5830e833708843b3876d107209f417e8119158611bc1264121957201f416f819b157a29943b3875f0eda03d40138135104e18bc41c82d50a92174c2ea859702420a6c14f882104622b0c13e8aba8337250c4a0882680fb2b1c03e89431282209a03ec1d9015a2ae426581d303aa171411085c315760ac4561846f158e1d9c3b6877102ba0bc41b98ac105da0ff403e86dd05c60d7c32782c90ff62644162852307960464306824d0e5e140c0ee825f096e098c0cd8338859324840e981d50b8a11bc0ae864f05b6158434a81f50e5d07663b38ac70ee22af41f28a650a2a02d40ec42c182fa140c29441d9815a2b045638abd14ca1d9c3af8ab903b21bac347882112422aec295877713ce08f2158cac70ee224cc158831d08de0e8c1648ac705c624cc3b380ad0eda1dc40ae82351576086c51e81d303aa145c2e285c306be2ae41608ac100fa193c400838f0462264412089c90a050ac655e8a6505622aea18ec2c906860c7456043a384422ae21a1cac712661d9c3ab876d0ee20ff451d888d1576209c4ae88010c2a229c4ba8530863b2b1c16482e312661dc455c856b157a29941588aba85932b1c4998771116e2aea160cac712662ae42b58abd14ca230214bc2e3058e199c560428f90e21c72144c7fb0511091e367829684671154561421d8e5e1e5a0fdc3ab12661a1456141f7858e19a20e6c55d074106ce27984e31081051e52189a90a3d045e24283b108c103fe277888a81f7157c4f382a681e3279407840f381762ae2078c91f0639035e3fd87f71141033e1c381f68163135c123409b822e06cc0c8407d958e1ed440a4063810a01ec4e24027874a2b0c3f083ab1476166c1df84ab077a12a432d8027016201f441085c5030e0fb40bf84eb0602026c5088a8114fe131c56187e11476166c3d780630d922aec0e6890d0c2a1e042d3409b94760f64519809b0a4a297452987af157607343648781087101f601383a3077e0ef432d83a5158628ec25584a910560d0c27c87af00fa061c3678571157a13ac3728a65098d01f601383bf077a196c41583a515861f8451d84a906860d7c49084f901620eac0be807d01ea04d416686450ac2030c2988369157501f625480f500f9030e4b9896d05b501f601383bf077a196c41583a515861f8451d84a906860dfc078837501860eac1d28ac314761f8401383bf077a196c41584a9068604d40be835f124213e41bb807d016212ac27582cd060219145198561150229fc06582ef019e035c3b580ff07a9033e56189550bbe14c406781fb02fd030e4e882c1061901f61df83bd0cb623241df85c5004e0ef432d83a5158628ec25584a9112208cc03e8424816302c40c283eb004e0efc1de865b095612a41d283ab103e0e8c1548571157a299425180f2816306141f58027077e0ef432d83a515861f8451d84a907561ebc0318abb0d9213e403781d106c21abc1b28821071203ec2ad80c305360a7a013c3bf077a196c1d28ac30fc228ec1d884ab094a12a41d58a1f110e289450b871f01ea08740c283eb01e61ebc2978027157618ec19b80fb01620e240a38964843b0efc1de865b09561ed429684ea81f712ac1d2818507d62aec19b84eb004e1ebc25480f5103e2b0c3f08a3b094a0eac2ad85c301f6)) (q (ReplayFast.packedGroup 6 0xb3420d81d10155037611080ab0b9e0f82052c301157101961718887144a288450b804f00b6043455c8abd0f3a18bc16a80830332019407d80a505e611bc0808ac3085e2aea052c02702aa0c04072811708b611840ee83a3024203741cb85c508fe00f411e84b70ff621c4052826d03a20ca419280bb10fa0ddc49280b0821b016c07d81d70be22ae207dc65d0f4203ea02dc10d02a2016c00e8ab880b7043402d8a2115760b140a882bf08b50b16179846f0a61043602d8a2102ba04340558ab8821b0bbc07d82bf021a007455c42bf82ba12c455c410d82020bcc22d405b82ba016c50b8a21144a2e04447810d06022ae2086c10d02ba2af4238846f15721b3c01380ab044200743db856f1576205c1a6410d821a12c455c410d82ba043400e8ab8821b057422d405b8fa62ae2027c04f00b61ed430287d31571016e0278a21144a223c44682bf06c2181c1d28abb08f60b143c28ab90b1e228c453810d01560a6c38f805b104208c21b0c7d31571013e55c8abd111e2234510804f057e009c118815d003a181c2158aba809f1ed40278ab902ba181400e404f8f6a223c1718ab9015622bc1b083790d9e1504027802704622b0a12fc2cf04bd08364f484850419094e0888252815b2ae4056830185be03d20ddc11902aa06ec3368568815b02b42e08ab90b860a742b58301104e1144316855f16aa279c31c86a70c5a2ae408c856302aa06ec336819108de2b0c2178aba8ad311bc0c84563957202b42b185690ad7207409a896f15822484250456996aa1704413863901f5158e159862884bf097c3b98460861b016c186455d87121282166c91110ee2ae2121c9e704850b0616682c088530dcc214431f84be0c7a2a9c13502fd11ee23d8aba82e705a40b984c68a970e14250453d88de05542304539958628f4499857503062dd403740999572196c04c4533957a1b1c3ce85f68a271a340a144e3958e0b7c2a5449389e6138c28c4457957614f42898787054109160bf861104890fae56386cd01b2199a00bc6310925003e00b800f00262b1c1f584568a631854561452f802a004c495452d86f21dd455c44db94c6136a292c82105661482291c26d1095148614d829f13ce155c300451582aa045a283cac31476166a27cc42502f113062818682890f1cbc36b817c84d30c8c134817e81132084159808888fb2b0c30a860288930aa43be442b8c560b12202c47d08910f9e1c482dd06bd0f760ae8370865b0cb42b4808309e613121eaccdf0a0e13021e9c3e715a21184029819086232b0c389818d0f9e227a130c8f3080906be2b082c305b504ee29f8846826322f456140f78afe16043958e0e801b2aec2158c5b03ca201c09d8ccd026205542158c5b03ca201c09d8ab9199a07bc050800b1a5613f400684d507da07b473f83d30c520b7c259855f062224841c38c4b0ffe31c463780630bea03dc16d8f0b022a0f742f284bd08960e7c0d7847308de17641a487eb019615d412489571caa3ce413083d48263337c2438c4b02610f5671f83d489ab346c1db442b88562ae40f0809f0b8a2322263c9e70f0512a649082df0985129e07484868857003c00b824887bb118c1e9c2b905760922081c3d307ba0642054c42b1581004656187dd13560ce2006c4c70152131c02284a9074a2b0c2538103157600342e2835f12420d843d080110632259455c86eb0d9e157c56080df0b1619aa081c4a7098e06141d2800d008a1714254835f12421e84561801112ca15ec3d8855f0fe62aec18c810309a913be0dd86a689ab2af40eb44c7877a0922054c0a91571076e6af81db125d130e2e284b28983339c4af4103904e040c0bf43ed84ae076a19cc3ed158504ee55d8d1b02760ce40eb44a99abe24bc0ed80e9100d0e4e0eb87928217042c0938392894b0eac4998750894717bc5614457958e172c14244559a7e3552215cac709c60b2c2b1442799e633d435d86c115a510960558ab887ab37bc35c8ecd1c06133c707858307a906ce5638751095e2af431881b2833715540cd414f9266053a20bc6270ab10fee55d86d5084d0fd63ee818287db14745ad852087cb187433d404b9a36012a1ecc4710ce10f5671289b687970a740bf87f30a6620c443443a393d211821cac9bb158d080e26182cb09ce12e20fec0ab157100863ff8d1b093203a4010813b157613540fe82030e8600140e0425984b22aea197cabb0f0a0cba1c1c40f11a10dd667a8cf31a8e3524101874707710d36295828f0bfe1a1c1dd842a866b06040db8031038d030607185e30182060a122c65111f5000e122820300050ca649083648637105c0758412861b21f44268471031503962a480e509890aae0b48854845f208422d40fd81562ae206ccab913a224cc51e861d0fc2259c06c8379111a0dd41b9832908260c342a08545107a17b407e838281b324cc171861d147a0cd44e887e112ce269c4d480d904521e143c7878d157202ac07a889105e20d9441082bb0572248414c85ed045e0b8c07a80ab111a223c486843906360e8c0b48599072a085411d82aa845f0c3402d85410cca0b943da827d0746166455e40d9866a27444998a3d0c3a1f844b38329111a223c55c80d90c0a08bc32889e70fa60d3206cc33513a224cc51e861d0fc2259c194888d0f6a20f406c43a393ca157c3d887ad12f2) (q (ReplayFast.packedGroup 6 0x6d2063cdf7018d05c64a781708397253c4da40c78396031a101c2c7040507ce1d281f302bd080e37385f100be074c2e241ff958e1ed41764071929601c20f9c64b0405073668d894a82bf0e940af41bf8c36147a0d7c293116501ee03b807b010e14e2097c933039a04ba0c6c3fd000e28ca0b8cd3b035d026e237809a82df1234231416b9bee06fa0b0c7850c0a09640bf40a987e6293451e80a8827f1e1c3c0835c826f11bc0b08778802f299400b40fd874a09ea076c6cf096d02362af808d0cb1033e07483d51999032666f8232818f26f4112872b1c1501c6424873c807300e41598385084a0d5201cc425070a0acc55c850900e22ae411082a1019210941598ac10dba07ec0ae846f070a2aec36a8a3f019e031c58a81d705da146411382ab08ba13043b087590ede13cc4f4824d005a1a542fc8119038e158422f869b0d3e1ebc31a83b900720352063c2b3070a11bc03880c9084a2b0415086dd15722aec0678a3f0daa08840fd815d018e132c10d823b04560eb40768ab9056600b407e82e11032031427c40fd82ba1302076c38d031a071c08c873501da0b7c16e82ed0a321954342840506c621fc3ac876f09e615841e383c906ee0fec34f8ad1040a0ee41a382ac81db1094159838506bd033e170835e81931f4c55c407188de01c41e880fd0c7e0e14159835e818f13b411c8489019d01c61d383a901720acc06388190a0605bc560817101da05ac06483ad05421b741d58abb06f206145608a3f064601c42c3858f048d01c61148137027e162c038817e81930e9c1d480b9018e20640b8850301da0dc4159846f1572032401482c308b903b61d383a901720acc17840c785660e9c1d480b905e21ebc150816f15820acc1d383a901721b74237837903e6052c58a81d5157605c451f813f01da07fc0638ab883ff08540b5822913d211720f9c2bf046a08ec1bc87af054205bc56082b3074e0ea405c86dd070a2ae406381f30c7e0d7a0f9c371075a194c0ff81f306be081c0c28abb147e084c26c88fc857f0acc1d383a901720e1455c80c7043618fc1af416f80020e14159816f075202e41aa416f800211bc1c282b308b605bc05c8354857b0acc24682bc84531e8432984fe842708a43c2821285432b1c27384d2848f0de41238323158228fc3e0429783ae0f6a143c3a508c90a1632e885a84f71714118413b853604ec21d40e981d2257c3a08835094d06be68d8abb10f606bc2748d331295095e1f98a3d07f1093e39d895e848f0dcc55c406795820b1c033404789ca011c3e5424593a21c2a0e6ca3b000e1f420b9c65f0ab1029649981d9075602942418462814b09141238abd0b3a17f40c28173075624cc5638459081a091c55e82450106262412781df03c202942d0891d039a17f2052c0a5050d093e49983ab0929091e4998ac70756075c080424592660eac24a8244814b157c0524245829624cc563898b130a075c55e87a90989090625e8407113900de01b8970827304e44af8741106a2702119c05519ce1d041ea8ccd1381015e0b3818109fa014402b416380aa058a112ce270eb507ae71387a283cb389c2c241cb8d8a384207bc6b901ed06fe35c8e10836b354c12b41af9aa624ba091c1231a5106660918d2a8017048c00540a1814234a20c0c0a11a55059e050800a82b71ffc24c41478ffe349a074c0e9091d0516074844682730794247406d93a201b2095c8a1065903ae0a883348097093c025409981d6151a00ac015013104860ad8486822f241c122407180e2091a08ac2b30e3504360f0852e82030a1456340dd94921f9a060c2df052d02c61198ac2815b27a40d740a593d20902046c0e3070501b630e85ed0fc229344b340659266089a02dc22107b9015e4b081ea80ab07942234051957a34c42748454809f1b1c03686570c220daa003cabb157202ac5c08a1f00b60b8c446888f110e28945108a17009e01943da80dd011a2ae408a80511586040405280f102aa1b3c3f0859b00aa2b0c0038225124a06d401a8193028e0b6421c89cf05ca212a02ac515004e0e8c220846108fe122c22d82b90ab6061405d80ad06ee092456881bf0162015425c805710d20a7c3fd87e2815b2e0450f805b05c622344478a251442285c02780650f6a03740468ab900a22b0c080851502aa029401383a30fc21104367814501e2156c056836d06ca0ca425b829f0182039c436805505421e54198850c82031e1c48787e480ab0a6c17282a10b1e100a028cabb009e0b8c50f805b00ca1ed4446888f1702289451080dd15720404171888d111e2e044438a1f144a2884027805b00ca1ed406e808d1572055404d8477004e1184245845b05720e8c367822100320434273864b025601542e2865b00c201fc05d8571030206e43d780510ef61c1a086c05b0f3a0b8c446888f1702287c5128a21142e013c03287b501ba023455c80ad02aa009c28a80a50d9e0e8c0a289a30cbe1532080cabd0c85037604680a50ab602b4121865f0f421bdc4f3815d157a0a442ac8ab909ce08a40eb89e70cbe02b405580bb043608e411586cf004e140425c803504f2072c25d851f05b225e44d9408d88ea11c42378ac30d9e1f8428e808d15861f8428e89a90b3603c455d87870f0204e2046c46f15862ae423a84711616156c056827b01ba02340b38699121a) (ReplayFast.packedGroup 6 0x231401682bb0052071c0d0845c812f05a442a406d884a084a030c06104062ae2030c2c700861b5455e85330f3a1ddc55c868f0dce03d449088210a41010e0208ac7077e0ef40218abd03ae2ae41f884ca8087010c30c8ab88087010456380ef077e0ef405c82df00fa0e94561855f07562ae432181250f3a14cc036864300820ef4299879d077e02e416f80bb04421b1c1d28ac3075605a449084a90652247c48c856f03a2128416b81e100c204341bb844d158208fc52687e10086166c0598871139e21f4186884b0c9211e408c8097015e14d42d3406d8bbe167403683190d9d01b6561829f033601b402e81e1149a1544560406d95860a6c02e852704ae13cc085405d958617b40df829a80872b0c2f686710a3e0f645ba8193059207c2020cab9008201b419b8ac10086017412d837313a228f436980ab02d2088406980cd03120e8c0ee84a10a6612da069cab9008201b419b82031581010e55c804100da0cdc560805d0abe27440558ac705be1d4455e84370c3a1e140b486e7094220840a681a5028212d2020c05d008624cc51e806d02d2010455c80ab0be2080c0ea81d3158217140b287e1026a0bc41bc80d30ada207c0b682d906d2223c36440d380da017451e893315821f8403782f101a60b8c16e84fb0211034e178837900da017451e893315821f84037816906be034c490858f0832157c073404180861b54036805d02d22af406081b9157202ac02088210ada207440f86eb15820a740e64041815603c455e879d0a6624cc36a80410336053448c84a1158204bc3f0850714fe19243d54041957a2994020833f0ae906e607a8ab880b30ae41f3404383622b1c0778e03199a07bc0b382df0ea234c455e84e90aee39fc02e83d700da3b340b48def099e016441082fd11f23c2c7718c5b02720604028857d0b06010c25784f30371016656380ef05be1d4455e879d086e05a402e855f00da069425a84af09e6135c270802507760a7c55c8221015602ec10d8329045a016418f41b9957a18c418c86e10d9d06960778abd0f3a14cc16f8437041e077c0f085c506be1edc2b7814d096e217c02085ed0c3610d44c1851e81df1094131406d957207f4077805d038a2b0455c8169157a01b402781a480db2af40e28ac1050e1da43ac805d149a13dc55c876f04fa07f43f0871f03720cbc03641a588de14f40d2803d07de0642143c287157207f4077428780ba07145608abd025e1b1c5268ab903fa1f8438f81b907220cbc3a4806d8c0a1b3c03641c5838a080c55c41c5957a1b1c55c81fd0abe0714532828709420b1c49086eb0f3a20843bb82ee850f2ae40fe854a838b2ae40fe8ac7072a077c0f085508353119c23f846080bb017455c415b8576171410382d081df132c2b2823080bb2b0c0fe805d099607540e9827a81d311ac264837d038901760748ac1157a017436a81fd1572128416386e70f3a14cc410877713ce12da074c05d01d2013c55e40e982d22b0c23782bd03fa2ae438f81dd1bde026c6988abd09d233340f781670aee0a1c79b8e7f00ba1b547678a65048e279c785879d0a661ddc25b80ef0942312c71f80e9030201442be8d1b1a4a34ec09681a91092056c1728c5a850f0b7c56181fd02d20a1c15c82bb04922ae405d847711de08fc116825e850f2b0c118405d95860a845638ac315720b7c1798ac3157207f456382df017623340b4805d15862af455c81b905862b1c0fe871f02d2077c0f085c505e20bac1bf828708de2b0a143c53303ba214a02ec99b096a138425f828700ba097a179cac10dce0ae415d831c850f0bd419341b9957a1e740fe8ac705be02ec3638169044211dc1798ac702d210c423781dd08ee0b7c46681df03c212a42e284c3050e0e1c4f4803d0372066c0c8804107d213cc27142f39336206c270822d04bd0bbe1dd829e82cb0e2401d844480030004163885502ca05e20cbc1a1032d0b460c385710f5e0582091c00b09fa346c09142b58d860e2a0d4ce031bde37dc70584cf0b060d4c72a810f05a239840d4410f9bde380c267810e85330ad410380f4846b0a2c433404f809e0a74302855281a712cc3db84b680db27442fe829900d9027e563864b1159013604f855c808733340f78f39158e003411a8042802300444f4823c80232b0c3f08a4d113a004402680d2835316940d484cf12b50b9636a8689087e177429042d594922b4a168ce550b221624730833b1c7e031a05bc8f505a1000e00180b6858b0a6c452818283533b8c72a8e490b72397413887e907861b6c0d48ef91df639cc4dc84430f990b0e3c28077010e0bfa15fc2df05c60bb20a9c49b0655051e0c28153005a21e43da401f9a76051c00f894e855b0b7c171850e853b223c4d2425980ea01dc1f1424f95820dcc12d87a5049d094e563893309b5093e12d8305016101960328ac6848f12141ce853c8023116444e838f0756004211ac18109aa0fb20acc72702b1007e00f80ee82531e144e8861d025108ce3c289d107c905061f984a3095a19d41fa41298a3e0504094422982aa2152112cac3126e11f2109c38505660d520bcc3730cb60acc0bc41f19586060c4d181f100dd0836673824e840b14f44f3829d04a608320b8cd3302e107c62798256836b253c0da416f856605ba0f5c95b03d5073656187e103e106d66998d3b039a)))) (q (q (ReplayFast.packedGroup 6 0xef432a81ab042d027e0eb879680231554008403b84e21f1c13989230b5202e2013ce5d04b2251200ac73b007500060138ac3000a0004141824708de027c36a8a63110e28fc20082290bca14f441089e90fee233c00a8261040a1bb204fc155004e2b0c05f8ac7013e057a05cc05f1e0602e412540cd8572192c0de4001819a009c56180011581033606580048187155400a40bf800a14da05cc27500b902d6030824a81670c542d68097062e3b8a04aced7012902c670184cf0b0502b613a8060813b099c2d5409984ce3bca04bc7e90b5502563f48ef2812739842c840839cc239e2005c00b0aed01f6137857680db059c27e406b801613f2034cf370921019679b849c80c33cdc19e405f9e72124202ecf390679013e1bc8364808b1f6c0a9404382aa03ca020c159157900ee0b1895e806f0d4c2c64027800a009c01d8431006d00ee56386d5101900de002891d0abe0e82015c87100b9009e002802b056600dc01383bd077e2b041698179005500de12982e3012900ae0658004804f05bc01340298b7e04c2013c0050fee279c2af8015923a0b6a008c91d10cd00160208011000a2ae4055839d158618743c283b1158e1b5451e83b3076a0eac05889d10fc21f5c560825b09420dcc163824f12420e241e083130c0a17141bd818700be08243038647105a2af409483fb04ee09743828093046500160208011073a2b0c1d98485075605a455c8221000a2b043f080291572010400883b5000a2b041ce8ac30fc2186411080ab00fa0ec45638a3d090a0eac0b4879d053a157c14286cf0076009c021816900820eac0088485076a2ae4110800515820e7456187e107622b1c00a86190076009c14e8299050a1b3c3b7855f0f3a01f436a8a3d0766113415d85c5118a00ac507888d0f6a1a241dd852b0c9a153418780350306062c09e88c280571e7432086cf0eb202ac5638ac309261464022838906ae1c442ef870900d200dc01584ad006a0344082861f0c99011656181e7064a0a2c289828900d620ec326404385e2059444e837f01c602ca014cabd118a00b415d80290bb100ee17082070b8a00b42ec8029913a068c4c640279572010400880051582246449083b1158e0a7430c839d158600543ac82850d9e29fc540876f0f3a1f8411080ab00fa1b5451e83b303a212cc15d88c5004e283c3da8689077614ac2a6843b061a272c08c864907f5009e0088041073a2b0c1d88ac7147a019200ac04100220e74561855f07622b1c0028ac1053a1e7455c83b505321f8430c8221015601f436a8a3d090a0eac0b485eb0a2e0ab44468027008200441d88ac7000a2b0436a85eb111a0eac1ce8ac3147a0ab428b829d15721f8430c80ab00fa248448c81d10966037441086f70f0204fc00a82f8804f009c3a9813f00520e240b284c31042190411a40298bbe038c04187090e1a10bc36781e910ce0a2c0148035089a0d5c13c86fb083900a6178837f113a02ca013c04100220ec4563800515821b542f5888d053a01f437b401593962132002cab904420044055807d00820ec456386d5073a2b0c51e83b3076a0eac163804d094201b410183730782248455e8821089a17143ce855f002a1c4432080e30b6e17d401380050502060c4e184f0804f08845618169036e03ac0c981a70a3e0a6c0c1813d061d004602083ab008601845608a3f157202ac013802915861f842cd807d008a2af42f881d503a61714178837f026a004417182070d9206142c589dc802300ec021806115822ae402083ab0c32009c0148ac3147e1f842cd807d008a2af42f881d3053203c405581d50b8a0bc41bf806f0abe05a42618921009e223c04b87810f0e1d3405b80e3044a1b3c0084097808601845608169157218640208027005228fc1d58ac30fc201bc01d859b00fa011455e85f103a607542e2829901560bc41bf84c31242013c447855f012e1d8404c831913ce03b204bc04300c22b040b48ab90c3201040138029147e0eac56187e100de166c03e8045157a17c40e981d50b8a0a6405582f106fe130c490804f111e04d436a86f6809f2b0456186c9075e162c00883190d9d011651f86d514ca1e7414e80b5044e03043b78a8114fe223407a827d0c62114c367854d13ce108c1c588e080772ae40308ac1005201f456180430082009c0558a3f0daa0eac02c803b013a23140228abd02ca05f453280b5044e20840c3876f0ec21d6444680e10c62279c20a84530a9e14e2014c07d008601845608029026a013c2c58268809f2ae402083a70752010c0308ac10052013c55e80ab147e025c09a816901720e3c056820716761b542408119044200b40cb8644815b02ac5608a3f074e0ea409a80b905e20dfc1c78b3b0c9e181401386d5075612cc4908389019a02fc44787b50c0e05842c981ad0f5e0884016864501aa158405689910fd60ff408287610bc502fe302892101e22b041a88785026a009c51f86d5075610041768761017e162c0bf8593132202b434a40bf94a60e24490842d07be1554438814d0bc6030c41180bf03f103361d385030e5e0b4205cc2bb0e5e056a014cab900820e9c59d80ab02d200a404b8043008201845608a3f157203c411083a71676009c36a83ab14ca1e7414e80b5044e1dbc53f89e70c62157c0a386a7118a06ec0a4844f10721b3c2114029957a) (ReplayFast.packedGroup 6 0x3630c80111a36003456386cd09d200cc71f8ac102d200046af8def00aa39fc2428033158200443f08def000205a4055803b1a36003456386cd09d228fc71f8d5f00863b3402b888705c6036472a80f50176333470186ff0fa60bec27581ef099e316c698823b047e0284036813908aa1aa44b080b110f6043c39e8105128a169472e808304e200642308779076a171401783ab0812102c03785f7006e0c9202bc0110066003456386cd1582199a02acee3101a199c1f58a6512660f5c72a82e3199a39fc07a86ff0fa607bc7018c5b1a62028403684cf01ce04e422a86a912c202c443d810f0e7a04144a28e5d010609c404c826500ca1f1c766809b0f9900de4908524803311cc2348349023e0252008c01101561c7a008cac31cfe0aac2678e031bde3b3c68d800d158e1b3427480331c7e2b040b480011abe00dc1d5839d01723b8c72a801901562b0c0068ac7006e1b340198ac1147e0e74532840105c602ec44783ab026a02e472a83a7000239fc68d8749002208740c2811680233b8c0008169015600ec56182ab099e380c6f78ecf09d200cc71f8d5f001a34c403e830b0b061bfc17d8c5b047e0154050805112c2043c08285a5002202ac7678ac310422094225837706920e640344019999a026c11086ff0fa607bc00c8c5b1a62028403688f1027211543548961016221ec087835b0e7a1bcc2d2809c806f2b0c73f82ab01563b3c68d800d158e1b340198ac102d2000405a8037016a2b0c68d800d158e1b340198ac1147e1d2402b88210461015e73f8ac30556133c70180ab1d9e00cc71f80011abe1bfc3e982fb0a7a316c4728055021a048402b83b70b0625840878010806f333404d82210fa60bec29e89e7003208ec0cf803d11e217dc0818ef91c06133c6f780011abe07bc036830b0b06028477180331c7e00340288961021e00dc2d2806504e21bcc72a87f70186025a008cee3006638fc560800d158e02f414d80730fee004404b40739caa04142d280f90a8a066c34c891f123227344ea807302f60ffc20f806881f33b8c1b782af00d102d60218ac2812f003456386cd00662b040b4800114ce221c48e85a3052a1c9411080b4806705a4000809706e602ac3cb803303aa17141784097801a2b1c55e80bd14ca0dcc055854b05e212844108921012d02d63878214812f21bc290401f98b604e400f40698de601a2032c505012e0192040c271128a02d2034c5a900d209c4097824a80cb03e40328080813b09c413f8060812b1f1c04a809c816b39743e3826500c1027604e80b480c3248c2d680690496018407c810b024a1cda097c12f00c102d603480f9016904be28280f882531fcc121412587ae3b3a035c19900d50486086819880e31bcc0418e691cd60d2c72e890b11aa01c44a2408589de1a6a025cabd0d960c8200acabd0f5217dc437814b1339001612a801502e2012c6af800519bd017e0da83750259017613882650b52017c125850501f2017203ac0750109043606480550419042e782825080cb3c0c03240f99e06094202fcf0b00bd01a67858068812703e4049410983ca024a082c353012503f64a784d081e70eac22d40cd85be0332067c1d302ad02c60f680b0802b005406740dd808203740c140ef924222ea056c1e103be03f204cc27104ca3c2c05680991dc6010c76640b39caa0cec379402180421ccc02540ad84e2099405683d7016503ae3188a65082a03ac3f84085810a03ae36680ea817b2af43668a65017a1dda075c6310f520ad2045c5dd0115039e4d683c481c320841af406d814201b206ec6bf127d004e090801301fd03564f382a70aa5026676b809901aa01a4125879100c1035604b83d681673b3c5618ed701321d2c13a80610166092a068c63113ce157c3d482e88123155c04840cf828a033a056c27104ca027449180691e0602b412540bf9266027a05ccac714ce215a053c1990f7d027e51f86cd14ca0632040c061049500fe08786f28077087c45a403383a60842006c001013e054411080d100760eac0068821074a0ef40408ac312fe00b42ec8a4d0fc206ac0ce889d1301003601d800102a20ef41df8081066600b401f84ab00660032040c3bd077e029a01dc0d10002027c110815101aa00ec410856d02be19fc05580811586067c1788b7f149a1f844888843094600d4494403b800208841c98abd01a200ec00386cd0172244a01dc4310002027c06a800d899e00046af80bf013e33341358c5b027208841c98057030201444b08def01ee380c44b80f91e162af40a88e7f015602044b4801d0cfa205c178882b069e08fc0a5800d073e057c22585f706ee38fc0a683491bee3b8c56184f5021e00ea06ac15101a900ee2c6803a81ab00cc2728219033e127a01dce0b12b6392446b803b1cba14dc72a40d392421282068c00102a225a456081df03c20342053c3f10611027e0008169014e0cdc1d280d3043208fc116809f03ba035423582df04bd027e000816901a6086411d80a7066e0e9404f8abd01ba1b34003891281bb00040b480d3043208b411f80a7066e0e940d484b50976035605582df0175034e053833702d2077c0f085c502bd029e053800102d225a2053cac103be0784068403f814e0adc01f40d18156154205fc05504d6316a05cc23b010100ce0f081df02d206bc14988810066)) (q (ReplayFast.packedGroup 6 0xbc26e84710f72071c08c809103c500b600286cd158603044f380ab00ea00a400080050c62057405582210686279c2af869d089201d414d86cd1586030456080570fc22084010852480572b1c1d88ac3014a279c2af81d9092a02a42b7814b03ae0b6c020897b1326148428f803b13ed00a61b9868f001e12da010c6d903a202bc4254011810e01dc2af840f07ee1d4c2b3400b815600441b140098abe034c48d87f88007133c0878def1c06225c66f800b0616160c04980c913821aa4038887b04e21cf41328061001225147348e6b0696397448588d51296000a008cac3158211240ae80ab0ef2082c2388028801f20841784009899e0d6c08786f30101000e00184df0f8d00160028431157a00140eb82210156057410d823904560154007847702be0e9423782b90576118415082df09ce07cc1678223158202ec032800707a60fa4004400f800201540028abd046e03ec2af89e703ae0884055815d043608ec5618011001e004455e800503ae0884055815d043608e400082a90efa22040d887cb008e13941df805306b2125c08e811a801f032c16f84e7094a095c00782df0abe279c05582b101a6038c01587f910421b9a007cac10fc201bc00f88210576008419481d1001e01bc5608ac3000e0ebc364802900560b142c5884b0a7e0f2a007c101001e19bc22680cd00fe028c3d780c5008a0c4420940218abe279c11e896f122d007e0008ac101f6157c4f380ab0ade0bc41a782db06fe1fcc18d882701da177c2c580db0d01004600089e7157a00140eb82210156057410d823b046e0154329833715820ac441580d3104222ea002c00505662b1c0fd8055022a2b0451f817505ce2af401c8ac30fc2186405582f1102a1dbc00087a115822b0c4c3858b06fe0ebc03d82f7147e157c14d802913ce253406a854308e225d446187b8800b01545638abd015600040188ac1147e08840ae8005071201642b9850b0abe075439784c30b8a061401682e30e520afc3ac87610ede0a4406a858b107e10b408c866d0d7e0652002c0511dc6057402a8ac70daa00c45608e7f00ba04d400089e7099e37bc0658e55147e38fc7018cdf024634cc0558c5b0f42157c07d88270192029c2be8583000a11bc008815d000a11bc0fa8ac700622b0409a800100aa03ec41380f10abe1e8411086d513ce28fc55e80ab0fc2007c499813501f6209c078855f0f42279c51f865306a21aac30e80b70489007e00f882105760084171888f0f6a18e40f484170a9e22ec01a82c5124207443dc858f0842035c08c845710d100863978ac701e200044f38a3f0daa02ac09983030eb21dbc53f894d0c6a2644160886900fe0b842ca401f8156116c17883cf0f72093406288190a0500467678065199a270401f88210576004444787b50c72105c2a78c4b05220b1400f81c900c6017c21e8021006500460ae846f03ea2af43978c5b01922b1c560813501f6209c2af87a113ce38fc09980110eb21dbc207894d117618d41608529030e0b84296817f0bf2153c162403f98b60324563813501f6209c3d08e7f13ce116c00882e3111e0d7c367863901dd004670184cf1bde337c09180a70afa160c56380f10abe1e844f3813308021dbc53f8a53081e253414889751322133477d82db06b62464008842704e206d401f40658002157c3d08a3f0ca61e14302829101aa19b441f40059c0601742678def0002337c0918c5b0192029c2be858300a23b8c0188ac11cfe032c72a8e3f1a662b0c766833707ae333462589c1003e017c44b810f0066024c00882710de639a4735834b068a24144ab81c1000901460ae8221158e00c4560805d157a02ac02880590ae6142c0ea872f0b8a082c09b82f104822b0c03d802880a3057456380311582017409a80cb00aa2af400087a100ca11bc067839d03ea1de4117846104f60aec208818701fe18e4490805080cb000407d855f0f4205741108ac7158204d44f38ac300ae24cc3f0882100ca223c3da863903d205cc4cb897d10d220ec19c406595861f845638933147e1b54181813312ee26543b7808506cd015e000855f15821f8451f80ab0ef20bc423880570c361a3428883ab024e044438b405786fe157c56087e1147e02ac01482e3111a223c1af80571242207c18d813a80530dfc56087e1147e261c0a1858b00510176055871e80af16fc098817e8063015456386d5157a02ac000837300ae1284163842912420e1c1c087a10abe279c07d82db0ff61fcc3f58827011a188407186530ede197c31c82a303fe037c099820107e62b0c0188067034e26bc11e405786e602ac04482f08053207c01486ce80ab2af4055805a80071f1c2368e691cd60d142da8905000500964f38abd0d9a1ea455e8a650c62009406880dd031d01464f387b1132e200a019ce03112e1cf40194037807a0fa43dc40278002337c0908e3f158e357c028803712c205ac39e80c701ee009c084805c804f38fc063873d1c7e2b043798083004e0aba018c0310442057407481c3060d007e00f8715125900666f78e03099e0062021c1d709ce0a5c1658257094a147a00cc73d003100de064803680772af43d4873e806f076c2754033899e0062017c29b08761a642ab8832803339540f58093002209c405980831c7e251a006cabd01a200060068abd00021f4a008c5a500c9) (q (ReplayFast.packedGroup 5 0x1ec00d846f00221d4c0e4853b0f5e0a92001c00502ba001c23780030c320024563815f074a02b400e82371042118445886c7158212d44ce82cd001a00dc227803d006a10cc29140098006001436680ab04420574003846f03ea002415d851b104229941a1863101ca022c290400980060e240028a650d9a001c237815d0156057c0fb80f31582082c4024003800e00044f380050c620574263800b000e001400080d10196002471f8ac11caa337c62d8ccd138218c40ae80ab04420d0c4f3855f0d3a048406484c708de13a403a8135053639fc38f80030002001c00280d1019602ac38f807505360024560863102ba08841a189e70abe1a74263801708de07d41ce8779045e118415d8525096e1b64208891f002601e435e80af0f5600f40128699084609b40bb887c80073b8c00a88210db2012404880fd0322346c08981cb0b8a04b40c386391abe016c00e8d31000500560028a6508de279c0ae80ab04620e3c0798415013e238c3b7819100b60f3401e400b958e0a840af80ad003a0054410899d0cba1b8414d812910d1001e00089e7000a18c40ae80ab04420d0c561800b0682001c56382df00320e2430c823705ae01345608337149a1f84166802105720aec00e82490d8e007c14d8521005e137423887b9038e046404882c50306217414681b28043006400388f9158d007e39380e50ba2041c279898e803300045618005000e2b1c16f89e70c62057405582210686157c34e8009158229343f08619003205740028001098e005c3188ac300122b04055822106861c9c2c7804106e21d4c0e740198536006400f88210042148200cc0011586001400583410012001c05586191cfe37bc66f8c5b019201ac72a8ee307ae3b347018d5f00b60c2c013401782961d8c4b440098002157c00284c713ce0574055822106860dcc069800f05b60a3c4b7852100121fac36185970562023c02d8106800f0004561800500160d044f3863102ba02ac11083430d9a299451e8933002e03043fd8007071204ac30c80e1009a2b0419b87e1009e17443f8829b01221cb426e81c6800f0004561800500160d0436680c113ce29940a78933147a3b8c1eb8ecd0c62057405582210686380c2748cdf18b60344263807501d603240908ccd07c61f64048806b138203f42728def0afa39fc2c1802915821f8405f876f1abe016c27589611a620e6c44b892d10f600642558007003a008c25e816c805302ac014400b800a18c40ae80ab04420d0c01584491586029400089e7000a18c40ae80ab04420d0c3668a65147a0304016838901c20134560800b066e1f8402c82bb009e146c2a480e50866) (ReplayFast.packedGroup 3 0x15722aec000800308622b1a001c001022a2b0415980050d9a29940fd8175147e10c428c4001800a000c0ae8001015608841a184c7002e001c5638009054202b44ce868880130014001800102ba131c0038ac705be02ac110834313ce157c318869d024e0fdc56180091586001c56380050002057405582210686000c4f3855f098e005c318869d0d6a1acc09383f706e6034c021800f05b60a7c344898310da296453482d50a3d00265608603149a1f841d58935094a128c02584bd0c720072003c005000203440ae80ab04420d0c00189e70abe1c9426380170c621a741fb81a714ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800400a000000080009000000004000800088000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800400a000000080009000000004000800088000000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800400a000000080009000000004000800088000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 87, 91, 107, 122, 156, 159, 175, 205, 207, 218, 231, 234] 0x4800400a000000080009000000004000800088000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
