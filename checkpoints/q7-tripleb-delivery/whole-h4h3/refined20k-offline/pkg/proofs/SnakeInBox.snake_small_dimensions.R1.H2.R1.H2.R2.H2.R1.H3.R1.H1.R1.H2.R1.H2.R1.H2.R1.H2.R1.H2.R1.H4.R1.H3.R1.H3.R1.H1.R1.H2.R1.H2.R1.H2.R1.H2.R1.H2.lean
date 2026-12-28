import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b9)) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x12781e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x14224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba35462895)) (.fork (leaf 0xea1cc31833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1322240c809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x114197) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108175) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1de2bc5582f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe1642b853) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe618c29833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2444688b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635469853)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5d03a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x106a0b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c4578ad) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16a2cc51833)) (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f891) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0x120810))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625c49883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc29833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b44682d) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722dc53897)) (.fork (leaf 0xc21642b849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d239c53867)) (.fork (leaf 0x13623445883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10e1d1)) (.fork (leaf 0xde1ac3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x85)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xde1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722844c889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae15c29847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x104131) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4788b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c434831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c457831) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x63e)) (leaf 0x1762d459893)) (.fork (leaf 0x1aa1742a845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a2ec5589b)) (.fork (leaf 0xba1542681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x108133) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15226444809) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x101163) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(finish h)⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722d4598a5)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f879) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10d1f7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5388f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642a819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c437869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x79072)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19631c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43a839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x10617b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61ec39863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1b21642b849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19623c45883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4f01e)) (.fork (leaf 0x1722c454889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde19c31847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x133836))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ea1b)) (.fork (leaf 0x1131a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31843) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x11318f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b454831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bd)) (leaf 0x16e2d459833)) (.fork (leaf 0x1aa1d42c855) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc21742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61d439853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3a473867)) (.fork (leaf 0x15224444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1ae1642b853) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec35863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf616c1d81b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21642a849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635469893)) (.fork (leaf 0x108a0f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x6a054)) (.fork (leaf 0x15e2b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10813f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e43a869) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1762dc598a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x102a03) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1101c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c48821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de39c53867)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x87)) (.fork (leaf 0x1d22a453889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd219c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae15c29817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x20220430841) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2981b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc48831) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762d459833)) (.fork (leaf 0xea15422815) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61b435863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844f899) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d632c5586b)) (.fork (leaf 0x13625449883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc31833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xb215c2a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234448851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc53827) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c31827) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16a2cc52895)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2022043f841) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x112a23)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842f821) (leaf 0x122814))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c63857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5382f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61742d84b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c436851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434839) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62dc59893)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021f43a86d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0xf61bc3582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b21e42c857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5a034)) (.fork (leaf 0x1d22e454889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45a839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x10e1e9)) (.fork (leaf 0x14224447889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235462895)) (.fork (leaf 0xf61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bb)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xea1642a815) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2f45d89b)) (.fork (leaf 0xc21742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224446889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61d439863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762cc49833)) (.fork (leaf 0xb215c29817) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc5588f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6704e)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 73, 25] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1d42a815) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61b43584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c22844f891) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19623445883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7)) (.fork (leaf 0x1722a453889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429813) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x107131) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c841) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b452825) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b61ec2d853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4780f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c428831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844f899) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x12e25449883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xda1341680d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xf21642b855) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3a473867)) (.fork (leaf 0x19226444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f460881)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde1a433863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x114a27)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10960b414))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2d4598a5)) (.fork (leaf 0xbe15c29817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2022043f861) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61ac2582b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1101f7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10aa13) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x10e18d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1141df)) (.fork (leaf 0x1021f43d875) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a232463889)) (.fork (leaf 0xf61bc3584b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3646b857)) (.fork (leaf 0xf61cc29833) (leaf 0x130830))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21642b819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19626c45883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5602c)) (.fork (leaf 0x1d22c454889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023045f8bd)) (.fork (leaf 0xde19c31827) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea2f45a895)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18622c41803) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x110a1f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x12223c46889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [94, 74, 122] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bf)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa1642a815) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x10f1c5)) (.fork (leaf 0xde1b435863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21642b855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae15429843) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5388f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1141b3)) (.fork (leaf 0xee1642b817) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2022043f87d) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x73066)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x104a07) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1131c7)) (.fork (leaf 0xde1ac3184b) (leaf 0x128820))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1762ac4d83b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xf21642b849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c53867)) (.fork (leaf 0x15623c45883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x4e01c)) (.fork (leaf 0x1d22a452889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2d45683d)) (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x11218f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e22c457831) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61b43582b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4c821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b855) (leaf 0xb8569236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c63867)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xde1ac3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1a433863) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5782f) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xae14c23817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x2022043e841) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842e859) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2fc588af) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4888f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c436831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a324628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe15c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa25449815) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec39833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b819) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5b036)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x20238440861)) (.fork (leaf 0x1622bc568a9) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346584d)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x123896))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de3ac738af)) (.fork (leaf 0x111197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x105175) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1101e9)) (.fork (leaf 0x16224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5582b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc663a58862862f2c4c5ba43098ee22a5a183c76715350c165ad879518121e4a0c9c19316c90c0e464889c860325c40e742ff96c60bf45e683a085fb0e945b142fb8b5a2da217bc3510696072a17ac0850d462d92168c35b05a10bce0ed880f0e4a1c72178c18909d10bbe5798ade85db076c392876d0e390bae226844903a10ba65718b6885cf12dc172c5d10b510b8e5068a1116e90b764df82dc85c3281c5008b7485bf0f9c1f481ca8327064c4c682dd9386074a16cc29905420b461aa81ca858f0a445b242c18d462d5c08182b9826e04e40e842af96022bcc2d842ab8baa16a2154c8ff14d228da153c95512b2073a152c5a905470f8c1f081ca83272d944c4819313190a865ab82990912072c188837e85332d5c244829380fe03ea148cb570912021407d428f87ae0f540e5428987560ec40e842879ff24022100c2011ca90a161008e5285030804728427b8402393a13cc2011c99047608e8d6484ef04746b14275823a3582139c11d1abd09be08e8d5c83f707ec6ab426d83f63552135c1fb1aa5099e0fd8d5084c707ec6a741fd83fa34e2130c1fd1a6d097e0fe8d3484bb07f4699425b83fa34c212cc22119ad09561108cd484a70884669425184423342127c15d1969086e10d8ca4849b086c651421d843a325a117c21d1929080e643822f040631e2125c22f18e909265ac809b048f127c09442458dc2229211dc3dd039508d63a087da84672d8c2a7823186620e72116c7df0e561e6a027c04f0096234437e421f83b21a744af8696843304b45ac42179cd239ac103c33316c5080672480011c9507fe03f807a83fb34b40ed8d2e83f7352c6a6874c82bf34ec5d48d3c823b35640f68d5a821334040848d028017002c6898d011a06057c00582090442344c08e8cc719ae33a40058d1519e233ea0afccdb1746337208ecd031a0232f45cc8cbe801708c408e822119b20824665821f1976086c655815f03fa07fc100820703f6002c80390051875002e0058c4883f707ec62b4207842e3182100c20718dd07fe1008c7e83fb07f4647415f8432327208ec2210412057410d821d19da33bc66d8cdd19ae331c6648cbd197e32dc6528c97023a080c0ff8c7718f231cc633815f18c904766438c8119060474116423199e233fa117c22f18c60754632422f83fe319a116c6ed16b1088666681e9199d08260ae821f19710576110822d0412080c0ff8c891916320c63b8c7918e6319c0ae8c64845b087464c42218436329a10fc21f043a086464d421f843632a210ecc910006324a10dcc9f03b2328210cc1fd041232320fec20103fa31f2100c207040231b2103c217040e317a10bc217043240148018c388433002c623421783f63152104c1fd040631ea0fec20103fa31aa100c20704023172103c2070412400c8008c368413002c622420783f6314a101c1fd03fe31a20fec20103fa316a100c201040640047ff8c348407002c621420183f631420ffc1fd18b207fc1008ffd1ff630c2100c00b187d07fe0fd8c4c83fb07f40ff8fff1ffa30ca0ffc00b188107f662781fb96a6312a005cb4f187900260048beb001507e60048be9001507de0048be7001507ce0048be5001507c60048bdf0015001e0048bc7001500160028b85000d07b60028b83000d07a60028b81000d000e0028b7f000d00060008b7d0005076e0008b7b000507660008b79000507560008b770005074e5aa8b5116e107465a98b4f16dd073e5a88b5516d9072e5a78b5316d507265a2800a838b2d0400541b9967a002a0d2cb310015068e597800a83432b34005419f944a002a0ceca230015066e510800a8333287c0054197943a002a0cac925000d064e49180068323247c003418f91ca000a0c6c8e10015062e46d800a82fb1d6c00341778d9e001a0bac6cd000d05ce364800682e31b14003416f8d86001a0b3c68b00050596341800682c719fc00341618cba000a0afc65100050576327800282b7001c325800482b3001c324800482af001c321800482a7000c3208000829f000c31f8000828f000c31e8000828b000c31d80008287000c31c8000826b000c31b8000824f0024316800a824b0024315800a82430024314800a823f0024313800a82331884004410f8c3a0022086c5e7001103de2f2800881eb15bc00440f389660022078c4ad001103be1a3800481db0d0c00240eb86820012074c33f0009037619e800481b70cec00240d7866e0012069c335000902de1848000816b0c1c00040b386060002058c301000102be17f8000815b0bf400040ab85f60002054c2f70011029e0d18004814b068400240a3833a0012050c1990009027e0cb8004811b064c002408b83220012044c1650001021e0b1800081030584000407d82b6000203cc0b7000901de05a800480eb02c40024073815e0012038c0ad000901be055800480db029c002406b814a0012033c07300010196037800080c701ac000406180ce001202fc06500090176031800480b70184002405980be001202bc05d0009015602d800480530164002402780ae0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x103c213824d045e092c21b45818e6a2d722bec729101e146a2bdcf331e6215ec798848b1e6515ee5048b64873327044de839905b915e649d839b16c50a965b485cf054915de5b485d5054912a67868f0f07b212a22bac8c90941124e2e784928ae72a5c2ae8b6288130004204409583b202ec04a807a8ae32d6c55287330f3515be1888b6512062bbc4c54397957e2b141cb84f286a7076c1a9433583b201fc1e5807a8013002419a422d845a2d6a2b6cb6915e22b7a173c2e716d115ae3728809043d15a603a806b0879159e0368077087915962218b970879158e4fa8bfb13f915865ae884717e221122afcb690b662f042d6412d825a04c205cc1e90171155e2d88b688a9b16a45b4454b8b662da22a3c84116b9151600388e28a5b1e745ad4415882a2d92295c00111d914a60fb8b3683f307e430f40ff81fe2d5a293c98f16c9148e4c58b64861700041854521931a2d920b4c1db02d1105e20b8b64883310645b2441d883a2d9220dc41b16c9147e0ec807a81f303e45ab410382062d5a07dc0fb16ad03f607e8b56820304045ab451d83aa00aa1a4c0050691079e0f38b5a83c307845ad4069800601a20eec1dd16b5078e0f18b5a83cb07945ad451b83b61c7217cc00705f10e7e1cf8b628a331e645ad45178f362d6a28ac79516b5144e0fc8b3e874f0e9c5b1439d873a2d8a287cae316d114260048b468a0f2b745b444fd907e2d7227dcae516d113de5708b6889eb2b7c5b4412b82562d62094c12916b1139e2d58b6889cb1c0c5ac44e383b21a5a270c70716b1137e37e8b5889bb1c145ac44cb8e022d6212fc0090c49094e27b84fd16e5087612f82531a42348c68c8d1719e22d5c09f8b591a02341c67a821d19b61b8c66e425384a634042658b5719e233d410e8cdb0186337226dc2cd0559135e44d8c0f113d077e0ef8b5a89ab0d7c1b281ca841317640c4820889a727cc61289f889a3366c3f38d9c825f04bc5ac44cf93a2275c5ba4437886e3212129c2531a1510ae2158fcc899b10ac7e544cb84a63432213c4271961103e2078cc0899300e40308380898f2a745508316898b3e9c7d4855c896b15642a48b7287673aec1d98ebc896737bc43c8df089633c344e28f0e81bb0dfc06e8380895f1fd411581d3000a0742256ce2f119a38b2255cdfd1bde37c45e144a993a62dd2252cb5701f62e7407c44a391922262250c6e11131126649d89f2892b155c5b14493866213ca240c38717120e0a23ac0d90c1e0ab2239caed15d62dd2237c2e113f111a64e089bd16e90b961728b6888cf1a8c5ab8103171203fa231c555035a14c222ec76d0eea073a22ac2430482072a227c6b70df90e8e3a587d284ab19cc127c3a316c508863c28787039d08262ad83dc83fb075432f41fb8f021de40e7415f96ba2bc4394883e82bb257c4ad81ce82672d6410c8b970265047655183ee8213112c2238b72820f27dc61489f28017057c227811d03f6086c6a481fd04aa093c005815d041208846948d171a56336c678810719b6345c65680df16ad041e65a8cc90212337466d8d191a2e32f465f81070dd62d62084ccd7198a33546758cfb0212343a127c24f19ca33c467c425599e2095467d8d11001634aa227c41f1ae5057e6c38d85089e35d40af8d76889f086c6a2826d04ee098620f8d708437098422782531a22086c12a8cfc889f349c1298d0b1a02340c6928d19174e345a129c21b19e233e210ec20319c1086e101824f19cd080e129844f08aa086c10e8437040511562138cb2889f103c6614437886e2d646418673190110de6408053190510d671d80071c7910ce73b80051cf110c6742893b1d0d10be79e83391e7d10b62168f9d156a3e7a216cb5b1f3a150c7cf442b9f9206e47e344299fd207e47f542599fe200247f94255849e33ac12c840f0412331a127c2550852109c1274429881e3312213ccad16ba32bc17a8b56883f359c3c48d6888272d745788731107d103e65e809d197d102e5b48af110062b8a204c32906be0c2a202c84516b910067c084fb1f050fee51c8c2114750fde4c38b6487eb20f45ae43f3812607421eccf0d1e1e0d1c4ec8b6484770f6411d43ef9522304454c43ed8b5e2da21f4cb590dc2232437e43e596c60a240e8804505fd0f7619884e887a72d6c0db853b03c10f3e5b1849f0787012c1ce41b995fe2d720cfc8ab115e2d5c5ad803b01f906360cf818d03722dd21e0c0c50192072a1dfc4c30982072a1dec5350a722dca1ddcb6306720e9a1dccb65120228144ae8aef07490ede5b2898d1842263a0b8cb590e0205c437e43b585120e021d2c98916c90e864558b5c87370a2417e43998fde2dd21cbc33116c5014e0298b62872b0c9c22c843a860325cc180402d805a2d5a1c9c92d039d0e3e4638819113d0e361d08b6286f736846db413182622d621bcc76311450da64c88b64862f2c1c18b43598ab60e8a1abc76b06a71c9c38e41f39f6207cc7d943479e1a113c787434582662d621a1c1d311f62642096cb59172a04b204ec09d0d722d621a0cedf1de907c67a481f11e950cee7e9833a867f2f642d8433d96c615541d0431d863a3f7219dc31d1fb50ce62508b62866f2c3c5818b74866b2c3c4678b4686671dc454b432d900e1c7218ccb2106310c7e3f087e516e90c767eb81f71fb10c6e410881f039d)) (q (ReplayFast.packedGroup 6 0xbb2354c04b0d4f00bc28e415596ae120c0aa80fe8d472c642ed84428d3f1544298430596b62ac439883048d370cac185469780661472116cb5b0fbe1cac1168bed0a591a563ef81d28d2723c4295420399e2080a348caf116b90a1e0418612845f0a1c01e822e8d1f3a6c75742159b3608546ce468d9e1a117c787468b89da2f3427846899ec63dd2343cd9b0fea3672342c5db0b9e13da341cdc51b991a0609c8b5882df05bc43641739bde21ec6f8416f82e605bc290467f95562a420bbc36902ee0e921aec36306ba072a05cc08f01710ade6cd87ed1b390ac615b82b116e50e8e15c80fc82c71d2c55f83a302c61f6a336c8710cd9192643986488cfb1a740e7467b85ea03ea33ccd191a2e052c0a881d08cef146c0e7467596b20b4c094466d90ee2dd2335cf051e3119a672b83151cb11886026862082cb14540b285168cc711745484661957e0e8a32fcf791f1119762f3842f063a1684130833b04ed196e12981d08cb321d40e946578ec21d940e746559b9a378a329c69d09c5194600081ce86871cfc439886a83272d940c982dd0d420d0a202cb6512022bf41d241758d66138a065c4fd02ea1012063c0c70196072a18ac903062a2d92327c53b0c9b00ec1bf464b839e18ec0fe46498e8621aa315c2390c55191e04e809709bd191654f8a988c8722ac320c763114918fe5ad80dd0c260782088c09d0222137a31ec8991816227a31dc77b0eee073a31cc1b3039518de04e809b09bd18d63b7876b039d18ce5b2869d15fa17b21a9c76b06a517b65b289010bd9065651d8195146918c647b852a8c5f22ac3b888a48c5b21b460388688c5703343024629896e189e57884f4810b02145ab46258ee22a9454d462386220c2a310c02f019606ac28e461f865e0c2a30ec23f047a072a30dc20d04220baa30cc1a9035e226230bc2b3057e227a0c1c18302d1185625f84bd039507760ee8bb103bd184e106821103a1181e45e88a90489181616582b303520ab22fdcb6915de13d22fccb5b01ba0e040ef805f02d607422f8c031038e14722f7c6d909c5122e504848b16c917b65b28a05074917ae3b188ab114117a63bd86e71131165e5ab8103172603f22c9c5d9030e13a22c8c08301fd163e7b08f7285033d5c79a82808b1b3c4479145899dd23c0a2c3cee91df916167608ed6842f085c75544359d2e3aaa218c4350861160e6fa8e0a895f37d470844ad883e377a219cdc91bbd10b66e48de484df09bc6db4237846e364a215cd7b1b2509e611b8d8c84d735ec6c6425184a2165c77f425184a2164c775425184a2164476c425184a212b47614251842e10cc7564217842e094413582791cbd085e10b8e9884a310ac128858f1c4510ae215858d1c1910ae21485891bed10a620f85871bc1107e20f85851b95107e13785831b7109be12d841f1b45096e11b826f1b1d07fe0ec8013051e07fa11bc26304b635f2015c00f001a075402582f7005501ee0ec80c500fe08dc03d43578fda088c257432d8eee076c3a387290659092e0ed881f06ad080e1018d07049610b468f42638406098c2148d0883e707cc215459b8b3610aa2d1c1f30b45179e2cd85a28bcb3dfc7c745e39efa3e3a2f0cf7f1f19177e7be8f8c8bbb3d747b645d79eba3daa2e9cf2d081d17267848f1e8b8b3c2c78e45c19e123c722dfcedf1ded16f675b8ecc8b773ae476745b384f63a8a100ce17040116c670c82008b5f37b470045ad9bd638022d5cded1c05002e0058dae8b53002c6d642038b52080c67145a999be33da12ccfe104b109de7ef825884db3f847f242619fbe3f9210dc21b1b2d093610d8d948017086c0058d98843b09346bf421b8b52098413b826d043a086c6a345a9849a360a2d3c24d1b0109667f18258863b3f5418e442b9f8a10aa2d1cfc3085513367e084cc8b433efc26641f39f3607ca2cdcf9903e510de7cb8436885f3e5421b44279f26109a207cf3b081d0a1679c828483e33cdc0f8842f1e8507c60f88f4e8b2f3b9c2c9ced50b233afc256cea90867085c74a427b9cce09ea13ace6504e909ce730827288633974135421784f210c42198e5b042e39b2219c4331cf510c62188e88840338ac10042679c52099a12ece2504b910d6710825084f3163c13c84351c3e12b47184435886a38fa2c7ce090b1b37cc2c4cddd0b0f371c2c2cdb50b07367c20fcd8b04df096c6bc42639a3a092a12dc42d083e09bc1318d3f1a36096a20fc41f1ad510b6682842999be33ca117cc73045d0a1e638822e84b30a1c12c84291fdd096612c8ff6850f0a1c21684291fd910b612c8ff483e707cc7d7842d1f4907ce0f98fb8886f10dc7d6842d1f4510de0f98fb6884f109c7d5842d1f41109e0f98fb4881f103c2178f46881f07c47a94285850a10bc7a2428583e23d42140c281085e3d02140c1f11e9909ee13d8281042e39d2140c4331d0509ee2188e9084eb09d413d82171ce509ee2198e8084eb10c4747427384e609d410b8e7084eb10cc73f427388623a32135c26b04e6085c7374273886639f2135c4311d150806100826b095a38e2135c4351c8d099e1428267095a38da133c4351c890976140825d095a38d212ec4351c85094613d8251095a38ca128c4351c8109361268275043a350c135424d883e35ba125c24b04e6099c12e8d408497107c6b6422f84a2) (ReplayFast.packedGroup 6 0xfd23cac0ed03a11e4e6ec84b31bc637e2131cb5719e2098a3c8caf114791e3e49b852a81730ae405c40db89d2036c278478d95722b0c234478992ce25ac0e7478392d61ad4271477b87aa0c441a5869a839b0734006835b00621db23bac13b027a094c15c47738dc21dca255cdff095637646f1477392d2284c269476f96c6093c5e5838c8df3257437c476d83960f0428e43838a022dca1c0c0d10ed108a65ad82b303c1017e1c18bc90701016e02d805f01f10896112822916e51da604b851e8ecb02ec05e81ca899312145b940578b16166430680570eca1da206ec0dd09911da603e86c716c51d9634887650769132626481d08ecb076c56d8301118a17a23adc7131ecd015e2ce80570d22076c2c5875b0dc61b845ac876510162d723adcb570c1a1d6c4058b5c8eb7135c3ad8b5c8ecb2d8c5738b190ebf0cc42b2475d81361d4a3adc8ab115e06ce5ad81b30e9d1d664568aad0a251d5e0c3868a82571b9c37281ce825304a45ce812a8eab2c645734753887e2f2c21e416d82da28da20bcb65083a2e4c20b4751918e218a19ec051067904b6022812c85eb0bd45ab474f96b614ec04340038d8a000c0e84747877627e239ec80b15e62b9a36dca3717fe28f21dac819162e2b9a043c03b03bd01661a783b480af015c5b2805916ba25744058af315ce2c5a02cc73d0c1a16642c58059118a2d7440585eb0a762d6a02cc74f16ba202c03e808702f623142f5874701de074402c88af0db51d3e3638b628e8f124c5b14741830a13a239ec54f16c51ce60bd8169014613b2240c0e901da1202397c90f0a5504265788ae680af1cbc02b860d0be617fc2cc859f02111cce02282188dd312243274413925a18c2084c6e9021206cc5ad873516b90426374873302d2042420988ab16b9104e3b8889b10162d72084cb5b0e7a2d74405810908251cd640588ab09ad042611282290211104e462889f08261caa399cb5d0e6a22ac399473590161cd445784d68e671dc444e88c48dd31ba4399880b16b91cce39c86da8dd31ba40d98b5b118a1ccc4058b5c8e6717ac5ae46e98dc22d645ab86e9089205a43a08733118a1dc4450880b16b91d065ad816b0572122407f4735810e01f439a4739810e01f45ae88ab115e1cd602c81e5011a0baa399c8ab16b91cbe306853b16b61cbc46285eb16b91cbe4058b5c8e47243c48884f28d731ae40e74511925a14aa209c03516ad015e288805684f31c8c5ae40858ec6145a02bc0850b32167c39987410c1a17cc2ff80570da62d6c0d98b5d16ae00d439582250452042202bc733010a09e40d9872f0826015c26b86e90e6909e639982790d02135a13ccb5b04f21ce45ae47418e822d6c36984128e831cf43a04743918a17a23a0c2eb0e411cf60b582ea8e772c54573405780ba015c0f146818dc21a045ab473989ae1ba439c42798ec609e45ac804516c51ce63b182790bd623340994737918a17aa39acb57010a2d6c01a859705761cbc0f1822902111cbe5ae816d0e5d1cce4058b5c8e5f2bc427e472d8b02078a395c8ab115e0782391c80b08251c860bd81b302d11b8e37383008187030c3718b588db723143be88a082eb1b6c0ba422b96b204dc048812e80e303ec03880fc8447366c6ce82230456074238fc49f013610e238ec1df0142078226ecb5909962fcc26e46eb8e9a1d2c27646d7827604f45b9465d878e0cbc311465b81de07422e9c8c90c85098e10182630d763402235c37d17a60e12181c48b067211ac4fe42798dc20c0a0f6c1ed03a509be27484f3011a196a117c6eb1b122d5c1178cf104f20dec364826e898b131432e459b898a166a2bdc57b0ba50a067aa857b0501109e262842683e315ec0f845a78dd6169a218c669086109ce334827284eb19a413a45b38cd216ca126c6eb04990876375821c846f1b5c375823684371bac10d42178dae1bac3348216895b1bac36b84ac88531bac36b842884a31b5c33486eb04a11c6e36b86eb04f11c6637586d704dd096e37586d704b5098e37586d704c5080e37586d70405107e37586d7083e37922f3c4c50bcd07ce26281f28b4713142d14437898a10da217c4c5085d17767aa85dc8baf3d542eb42858af60a12207c57b1e5e103a38bcf551eb11c4e7aa8f5a8e23061c0b441c1865e10e202cc1df00b207920dec1bd0382072a386ca9d15422dd2385c33914262d8c19884388e0f23243be88a481ff04045c380fe88b7148c60e852088a7114c22d8b728e0b0ec401b838485eb0bd45ae470396d2206458c85068e033e047c18a7314ea0b8a37fc6d70dd6096c268837a8dfb0eb41d78b728df70a2419283a68df328144fa46d5863a168419d86d48deb183c44c46f3900a2d72027c04f0a391bc619c839c8da722ac5ae45a991f228d2005c6eb0b521bc46c486ed0da6002a378c24d00151bb610a8d748dd734ec2c08d3c898b13145b146d7845e2d5a36acfe704b11b4e10e821a8da31b6c35884e28d9f02fc0da86a88d9b06dc365c54f0a611b262688d768d8f0cc42a784e880830104016851c8d8b29e453b81d286b32d8c19883588d8715a42b381028d832c5c57341fd839e07ec0fe46bf8672284c22141fd8dbe19c40fe46bd864e11242b246bb9a3204fc68b46b991ee28d2067c0cf019a27d2356c331092e110a355c6db0dbe073a176c1cf0e92))) (q (q (ReplayFast.packedGroup 6 0xbac07480ed16ca257437c85fb070a224c49d8a90811b1c74052877d0a162a5c55f814d09d5022e0528aef12ba02340f3858101160fec5ae84ed14961cf2046c08d09da2064360405b96b6016c013805d03c20f4c2a1877d07de142c49d876e814b029405181e6829b023404581e6821b112407480ed08b22d94577895d021a11ac1c2837d1276150c1f7410d92022302079cb5b00ee03cc5b486150a9a155c152842508422f5c3d28423037204340bd814d16ca17b44808a0506d20e540e8805d03c2079c5598581110505364868b5b029a01740f0810f0a7e2dcc12f855916c524360e880ef01d203b4235838506fa24ec2a1877d072e2a4a0bdc17b02d705ac0b449078bb6173c205490596d2257440a49038b9e20645b448ff9f9e176c7e844ab9bd212aa47eca5705d10cf619e8b6291f736c43798db291eb01740e848f18652072a476c03900b123ae4f689e106d118e63ad8f788b070b841b441bb837618e2218c583086101ee04c83cb00f523a62208b9b0885239e5ab8083091203fa472c2cd036e0acc05f860d055915565b1849f00a21552471c1cf0f1214aa2aacb630aaa0d3c1ce48e1903e2a3a131c26311bf336c0618cdc91bb281446dc15d0ac5236638b8eb28a23259c28848d7813210e246acaa31479230e4038809039d0fde5b283f71852148a460cb65140a0da245fc6b713751d0630a83310e8107b622c89d503d922465ab8139112122ee19885d90e3d22de40584d69167026c28348b184ba37e4707450788722f5c21d44fb89f6141a12ec66904b910c6334843084cf19a413345b18cd216c2100c6690401085e334821687472d5c38e83a289f7305c27d48138bb6173c27d41ed83da07423ebc2f509c6204c5ae44198efa23243eb4287883a10641898286915f16dc2dc820e91530cc4249809f09d1228e18a879116b907e62dc81f891232d5c01a8596911f1d142be43cd879a25845b2475592d21d52037c44300de10e2446c5cf0bb6143a23dc47b078a11e2177cb6912ba0bba33acb5900a219d2341cdfd095612cc341488795e22d72442c5030a0a07420bec48b08fe12244fa895d16c9000e282800282cb05940be8516910725fc4be8a3491031ff439b44958fba1f6c0298495073914b62968bed0a2d193e2458a050c9d21fe40585d28007140c001487d813e13ca43dc143028e1d8439387450ced21860478344849f2d8c1d38b8f049d217e45388bb1141216e54f8ab9153521665b1855b00a20e7242bc7490a351be649886f890ab200c360450b8aba142c54b42f18ab60bc2427c543154a2d6a416c82d16d121360da802a8cd3387415f8e1a843719a410d884b1b21086e10d8da89097366c6ce8bbb1b11211e7698ed1079a25845b2471596ba2bc427e470f8e1e1c540e94293927627ca063cb570396031c149432186420c2a422c08301f201dc20d42f18ba20bc236ec931157e2a8c54d46a983761aa2252cb57091200ec252400d8eca003236cc6d90dba073a421cb6300a2126c1ce420f8426083c5b948419532303454742159aee10ac5ad8da51b4e08546c4826a907b2d9450485208ce72c5c4018af115cd014e339805316b120ee1e6895d16c920d64ba8a34905b2574414482b92d2284c4f9482995de175a331c8c7113116be55286628b5716bc2d58def1be2379c5e18dd8904f18341df854c8e2724e454845dd96ba2bc406545d796d213d460d84fa881f103c2ee4273881e175a12ec25d04e509361268da88cd3086c6d545dd8e26177213dc7131ed107c60f88f111e4d09d613a866904f63a92412c2751d411c5e13a8e9e83e307c438b42859e560a122aec55d16c50afe41282bf16ad20965ad88b716b91fce00a87f28f2f051409a89390f2d0a9e0a382a68173008405c410196ae04e43b281009047202c3b888ab04891dee4ae873c8e4305ac39046a9817a1aa2315cabf16c60cc42ae84e88be3183c31545ef90121a742f741ff86b617c2006c00d03fd1a6e1af869a85db054c17646a780921a9a200c4bd0ef50d561aa84b90cb905d64b5817487073e047c184010705116e22d8b648ed7201c392876b0a3510ae2d3842a8b2316445ab46ad878a1ab23f0c8010fc1207e49c8937039d205657984f6902312e425d81ca901f202c27a40d181a2147a406cb69077e139a402c90115fa264a34dc4b90d351fee79482848ff3013428e41fb839e07ec3a287ff0fe11fde5ab803102011fce30a869a8fe31ca428d47ef92aa243c2c6451395f6144a3f5c90d02c6074a3f4c8030ea91f9617681ce87eb2d741fa84fc8fc31a743c147df893611e2176c14702861ffc17647d981a203540e540c381862d5a097cb59025e2e34098457b8af6175a3eac8c512721df43e046a7817a06ac353425b84b61c641bd82151b111f3e29d86fd00bd0d165ac812f171e0d123e6cf150f8f1c5c79281f08f831ee444c47bd94e63e0a34ac7e30d291eee46388a48f73205c40a81ce82fb05f40e947b38042007c33c8b568f5f231c5ac47a995ee144a2c6c8f90a550a062c682808f4b25843d247a7820e1e961e48b648f4724dc110439392660e4a3d0cb6909ce2f6c2ab479f96b6079c5c581e48f3b21a460188668f371e240e7893713e51e660d881b5039503fe07f8b568f2f2afc0fd8a8e8ca71cc45528a34854f0a9c32943f59826) (ReplayFast.packedGroup 6 0x202003c29b04fa00a404380c3053e0a2c14a80cd017e032402d8b6300d601cc03b895d126e24e418d8aef15ce022c086893b07820a8c32e87f30b6a0c540728a35147a0694003873116b9001e3a7879f03be03d4087836d0efa292c1988a970ae607140d080f307760e9c249846f0922140400340af96ca19741e081db103e0c045b28b5d09121ac407687d716b600ec07c408185c21d1a003c00716e500a6061829b04fa0a7c14a80cd017e0314064805b16c601ac039807712ba24dc49c831b15de2b9c045810d12760cc45ac85810052076c40f808080530f04151865d0fe60c541868a35109e2a945ad803b0e3a08a407289a300522a9424580af01f100a64fc833900de0744014839a81cb0c542b7836905ea122c07c40e38cde1fd420c407796d20a942e781db0a9a207c1e683c916ca01da05bc581146d020635885ef16b901de5ac86b10bde2d72039c06b16c60cc402d80bf16b2033406480c5052a0a2c14f827d0536030c03b854f00e62d8c03b806b017e2d6414f829b01860d3c3658b5d0a7621fc5ad407396d20a943d083950b9e2d942a68107079a0ce44fa834f09161b2c04083bb0a7a14ec29b8533075a0dcc1d58b5b01f21dc44648a9b01e62afc31583970e721d043a680f703a212545b980730fce0be2040c33907760154119407780d6032414a829f04fa0a6c04082a500ee240c1da888c80ef0a54064829f00d6030c14d827d019a031405f8b5900b62d8c04082a5016220ac1e0833100ee2d7414d827d01622d6c05b806b053e0a5406480c3053609f406680c5017e2d6402d8b6301020a8c152803b01c620ac19880a103ae1df421082f702fa03742b480f881c70fbc43f808c816f021c1f74077816e039c07283b5015e2a4444987870f0a01da057cb5b109e2a8c38e822905ee0dfc06e80af0ad102de0588b5b007605f407c40b1954a1dc4548408d909e0782044c2eb16c90206040808707dd020603e877d151e18ac2ed85cf08162d72035c0c9018a09f414d8615029a2da404080c9018a18545b4806b12e602a45ae406b816202d405b80010192031430a8b69029a2d8c198805b04fa0a6c0618221011224c449c881f063604345b284890e0a038c03580e50076106c20a8b5b089a06e4552824b0e4e28ec47e8573052501ae05a80b116d2000449c831b021a2d9424480b700d61c9c000831b01f20bd4369871480d72da4185895d12d22d94498870501c60dfc4278331011a0bac078806b0ea50c2e0548b5c811316bc2108a9116b6213c0be864c81030f040ed80810616221c04380891521021e4278aa5010e2d6a1dacaf116b90c2e5b48939060202a45ae42938e9a09be44284ea821b2da44ae85fa81c7022c5788b5c80d701ac20d40e1895e097206fc84f152102a65b48af1101d022e481888c8113224c3c38077860213d2036cbd106f9016e03b80e1017e033406480c5052a0a7c13e829b0186043418580cd017e2d644648077018602245b2895d16c60cc457788130152076c02d806d0296206441687550ace10ec19c829280b70a6c13e80c50192033405f8b5901c22324086808916ca030c4ae8b63066202a402d8b5d1046202c17786150115016e07180df084618545ae895d16c61be41448aef0efa2324411880b0ef6016c45281d1114e2d8c3be83b504de17e41c2884f01d615cc24944238bf6202c5ae430b96d2173c30a854d054a18540ed85cf0efa11ac40f8b59079a2d8c19883c916ca173c211830b013a17bc5ae446b951e0fbc315884f154a109603e81de88472d640ed87a7103e1ac42f78b5c86170ce4509843a85271e9c27286b1103d09be49d829307de283c26340a9819a02245b2895d15de043440980c3017e2d645b183310df201dc07180e101be0324062827d05360f0417b826f000225745b182f715de204c198877d154a15cc3898a9706362afc55c8ac30c0e17ec30a82a309260c2c35f80a9114509be02d826f01e21c74427808c84df2bbc0368819105a1d54151875281e30744144830d0709022e4ae8aef10261c74427808a815329d42374089884a04343be80cd00ee038c07080df017e2d6406480c505160a7c13e829b0186221c0448887079a0f242eb40898152022443f8b5c81530f0419786bf0152213c5518311084612641bf40a980021c4c5b1831b0622100421184f481131df45ad846b011201f40ef81e710321d5442780a900ba15cc54b8b6301e62afc198856708861504078826e88d7076c3be846b03b6213c55181df01022d743158a8f1276207c2fc8b6312e601b419887e9087911ae3898a9715220c04315881f0c2a208427a442592061a444464423879a257420d442195462a421cacb690b9e0f24413410d96c604340a680bf16b20a7c14d80c3069e14c429d8b5b01da2d72086c54f16c5029e07780a703a103b646387fd0c5d01de03b80bf16b2030c46480ed16b903ce24e825e81db1ff4317407780ee241c5ae407780ee038c07080df019a0324062829505160a7c13e829b018603cc0868615029a0e5402d80ed011a0cc45b1410d853609f414f828b052a031406480e101c603cc5ad807701be0434210833116c5108602d81d10e3a05ec2a1853b0782022c5b2865d12760fba1cacb5b01c603844278aa303be1c740f080dd010202d41e0414d897612e41e040ed83a2)) (q (ReplayFast.packedGroup 6 0x2d743a847e98c7610623ebc6e5025618ec44747d5812e04c23d7c09d10dd1e5602280688ef73c1c78c4779961a14a2113cd9b044e36723b4ca051182149e5f885268ea32a3c05e86d5126e04ac3f045698ad2366a3a4cf8100063e0a3a0cb1915cd1cf6200829903951ce66cd803f1b390a4e4d48a1105250a1e5b28489050d1cb6009800f0e8116ce5ab884516c900360098015001916c60a9881b10f50736008800f039909d62d882748403080413a426d8b6216ca130c2010b65039e073826c842f039c13040818102085a393c0811de509360408ef0815f0934057421b843602ba133ce1504cd022e6d3808a83fb207c0fe472184722392081cb57006a0544081454b8dc221fa285c9370fa90a9e09a82a68173007c05c430b92be152a05ec7ff061500ae05e802a836b213c28540a789761c8203cc079014d01ae0da806a808700d409c8211008601a2229c23908a50b265ac86d705922dca35ac77d0cb50c6640b86b5118a0c62096cb59027204b238cc7490e311a3668c8d170d1a19e238dc0cd01821ebc44f47198d6e1d4238ac2bf0566226a382c7ef04411bf646286c58ffa22921b7cb1b06dd196e46287fd113115de6fc80e088eb08e416684748ae71b5c2cb42378bbe08da2abc0f50859136e502893113f9136649b87ee83cb224417541e383ca2e1c0f14215842a022a062cec70189046608c855d12621df454744c996ae00ec0cf80fd056622821c5c5810a8d046608c8b5716b600ec5b1847f0716213c3be8572883f183c20f44538f32136a1a2c1b50aed046608c8b5d0aba1c1208ccb5b16ba04645b18b570aba196c01d87fd021a173c1598007066215242ac86c50efa0d14547893b127224dc36a85570ad62d6404e884d087610e415184d9048206c40bd82ad058a132422986fc82332d7408c855d0e0b1ff43be88c506162264367ca8f07231b9440f41198aba196c5ae8b5b068a2d745ab811916b50d163be855d151e1b545b1893b0dca0e4208cc77d053e0a5c146829d02321ff42ae810d151e1b545b185cf0bee24ec0ec85ef0ad60cc42a48b59045602743678345087618542a186d702f61bf2199c77d06651bfe2598df880c30184221438985120e2222cc33108b1146e24f851a8dfb115c1f246d5927224dc0fd46c58076123c2a0838a8cbf0784396865e80d7035403546c185a60ab2359c7fd0cc71b6433145ef8d6217ba349caa3152d1a4603f87688d1b001438741e783ce160451a412982522d62337c83710721482334c8c7094109ee13d8f78883f125c1a6841e8cbf0afc1fa44238ffe108a1dace9316c63a9c1d983b48cbb030c14f88988cb72a8c4988a988cb3281449889f48c9b0d8c367461f9c26099a303cf81110a3e0a0f6c45f03d917ee30f81ca8b7f274c4ec870c89b3173c26c851b0c2916d649b89f10fa916be1108a968383173c0e582a30381018603780610f2916866d2808a87170e2c1bf458590522da22a1c2f70a85146e1f1851a8adf024422f843a8ad30d5c6ce456787c6235a2abc1fb0a971a7428e454385461fcc0e5453d9d8a031229bc03b04510e2e1c5837c8a6709ac07a4471867211c44fe44c98dfa13221c8c339072227e42458386899313241c3451d90021b421a4c3ab0691146e04b8438899b03d46e7442781ea10ca1f9c2eb07e5039621384cd01c914063868a9689cf3a7475741ed93b607b2262cec5018a3bb219bc33715cd12be5b1832307560bf21f9c443087e0c8c1f9425d9c1e0972256c0f51b9e378a24cc44300de196a24ac329087111ae4278a9688b301bc1444387870e2e2c1c242378cbe08da214c54f16c500a67c080291f05108e3a487f0825f024409741ff809202f40ff42c985920862145c28b039510865798854805700c4015441f87b611fc06684788253026c094441b8d6617ba20cc8c90946305444e423392022a8c57e8a3483af075c1d9823287832c5439e416f90ea05ba1dac43504650e6e3ff8801039d0e560948b5886f72da4579880e86ef24c454d43739bde21e46f8436f919614221a0c90b0d250cee3a2851a85570f6c1554333918a229218ec77111350c6e0ed881e8537362414d430b8ef21d143f842f988aa153214dc14d05350a9634681d11e1a1164787429b81ea1b241284179942e14220b5c17902d50a5647c83a4807f1fb43fa81d2805b00b401f4293941a26ac336886685170a8c204427d8b42039212dc5530df9094647d88df04b508be46f88fb045d092e47d88df0dfd08de47f84c48467211c2c24217908e16fa101c847068107a646f823683af237c47d8216838b237c47d84ac834b237c47d84288347211c47d88df0cd209420a6c8df0e35043e46f88fb0e3103de46f820281eb23ec1bd40f191f6237c20f400b91f6002c6df8dd681cf23fc18e40e591fe0cea062c8471db502be47d8dbc811723ec6dd4081908e3b7201fc03f0a3901de5b4854b177e139a039c8730cb101ae019802a80b723fc2d186d4805322140f486c4800f030c13e829f052a02fc064805b00d601cc03b893b16b224e405780c3053609f414f8295019a02fc0648b6300d601cc03b893712720c6c49d833116b22bbc4ae810d15ce00a4043800716b2076c40f86b10bde2d72003c3c10546001c3f9803b06de0ddc18a8b5b0d9628f43b88607066615cc0d181c50342) (q (ReplayFast.packedGroup 6 0xc2ce858b0c1a072424f83310a3601bc05641c990162d643be8574815b015c016c4d5122d00365b1800d015a2d940168b5682bf0c0433940ad801a122c5b1859d0afe2d5c016841d0c1a113402b8b57001a122c5b1880b000616742bf841500fe13540e586a916b21df42ba402d869e193a006cb630b3a15fc2c5859f001a25744b4897116ca02b45ac849f087e015c5ab84170316135401640ad8c1a00344b8880b12e602b2006c00d0c1a1df432d400d96ae1b845ac8b6304d21aa4001800d0396015c0ed812b0dca202c10f815f0b3a162c30588f9103e1e3c4fe8471040e26a4037415f800616742bf8b650332105a006c6e116b22d5c37280c30dce202c2ce859f15e2087c00681c916ca0bd41d288f902561ca40af8547111219dc4294269869e2d8a10fcaf115cd00560488097002904c65ac81370261003604b800c8393025c28f41998b3e062c2268014805b000c2cf860d16ae062c0dd880b0be617fc226844b00ae1d940e5802f005a0bac0cc86e509ae14bc15f85350ae506665ab880b0c7623142f588a1057e165c38e85350dad062e04b800c82ef1d9435386910395005602b81ca80072f8c0018017002200541458b62816f2bc405b400380060c445b240b9817209a41388b7282c3202c0e78729104502de4b4873a815b18ec2ba400380062d72055c4690b05000e20483150622183418680ad015600042ce858b17c6000c5048a05016e2d5c01d880b0a76058437380c30dc204ac3728b590e520cb43bb84ed0a0a23141fb416190162bbc10f877f12a902de5ab803b15de14ec00080b680071834405840915de0c4405583150c162574000859d0b162f8c1d283690d3a0584305895d08122bbc188831502ee0da41d280ab0e52220c51b818b15de202c4ae8ae713461ca40a1869d000216742c58be30aca117c001832d09d9062e5ac8a870ac5058609581cf13f227d40b08b63067206644cd889b1132110c0c588ad106e07244ec8b7512a228da1fbc2b90991087e40584d70a5e1cac06e89550c76087c34e809d07ee117c4d2843c8a5f202c26b8735057e1c7205bc80b016e14bc51b86db0f22077c3948a89057e04ac44d4955913223124a8ca6514e6153c27944ed89da1d3441144098b3a10245b1433d867a2da24a7c2bf115612945ad455f8baa1c7a260cbd1073d120e5b485cf0c2a157a204c4c1081105265ab80830906052407c494d96ae1224038494b957e2a5a46dc81f11b521060e582f703791ffe4208c1112591fe63ff833a837b06f43fc49499b9a37a4341443f803e006404882eb087d251e1e3832f0ac9250e5b18331092e216404b835c9283125c198806e927f2d6c5ab803b00e218fa49ec88d093124d613185a71b2216846e780f10dfe2d720f1c17f03c6028c275405b885e016a116cb5b0ec608b2499c47d105124be40484e2925b2a94548492b813a026c1f4467d8e5219f2070c1a501c104be5ac8137025d078e0f18b5a92532d6468186bb0299249e5b1839f17aa0bf2319cb6512be18ca492cb69060213d2491c7fd01da18645ad4223844613445ad43cd879a0f142b148f58e3a23d23d4ca070f511b3629d86cc8a6306ec29d85308ed70d3c3b548358dc21b1219ec5d105f508665b48aef09e9035e5ac821905720cf406b839c8ed72a945ae876b16d2202c455827915fa1cc441a84f48ed71dc425b8aa516ba1ff45ae8afd0e6228d447c819507f622ac065816508c6183418e88a102561f143b546c5918e1b12490c6e101d9191e3238334923f080c2e0491d8672126c08342df88fe0b7c414491b864a0eac1d44919835a184c10549178d52072a48ac953038d1f8e45587310a2d09de35082768a331f8c28c4913864a0742488c165147524365b4880b05dd242e40f8624871b011c1c64907954a28d240acb69101620523f0c6e50fc1149e3f3820a838f284c37084d28327064c16e8526837f071c0df48a98b9e22a2481cb5900a20b6c094486791722282432c86510ce30623dec7bd1f01104e37386e5082517362e786c681e7173407948ff80a6014426f48fd9156230c44d48fb940a0e4c4fd44638a76118a472c42b09a21682227c8c7089d1cb62e7872c90c32d6409b886082532d6424f812891bf283c23741bf837e072a46bc80b1156234a40bcdc31b9a205c5ae48d391362fe445048cb9bf2099a38ccb210e31228e4458a8e910b00ec23f80fc90ff3b24040487b886212cc5ae487996ba071425984308a6f14dc5ad48738c1a25745b4486d93de226242ac6d5151d213646282bf11411e4e03180fa8a1337343c9425994222c7c469850881cf039c12c4131812204c2424c4550d81211e379880b0a990d0e46287fd0685038607084b2908b099c13a482b840e267c22142859e2a0a12360c0bf0d8120a606087de847f20947594095847e025239fc2bd03f10d0e39f88730685209e1df828a904718ec33b482197ee21b2209c413039d10a63948a34823310a408c481b88aa0acc15645618ffa01cc2b04817885a1bfa173c23d05cd1f5611f82e681772d6405d87d490271c740e8480f825623e439742778ffa01cc4244217842e09da2b3c5d50acd20065778754868721b45fb83428e1f34643878d168fe70d343ef47ef80d6100422a46c1856606a436047ed81ee09aa3a8cec90499046608c855d0efa) (ReplayFast.packedGroup 6 0x2d94245895d13f10226049808886371e9c18d82a2907b0c2c211881e86132a94184483785d60c4c1a4437795460dda411c93b069e2a3a0b2cb5d15e22d6c5528195115605923c8c8a70f2120861e283db07be16145b246238652188a40ec5db0baa143a036c573109e01b2407c0470422082a400c039042207823ebc84f0a762a5a039c1d300e61abc437450d957e242a27ec00716ad01b6036837e84e3073c1c9827081bf143406f438d96c60a242ad838d09f90e161d5838486ff213c2b9837e8fab2ae454e8a968f8f27dc61689f48f8324c45518a9088471e1421141799636233c55e8178817702ec5b4430d861a3c3a2eecb63069a17723ddc77d157e2a3a328caab0ca1105e19484168f2322f41224775919a0b2c16d84a116b10a5e25b8296860b2d6c455830489f31dd427c84ff0dad00d60e88613006a08a232bc93b0ead0cee32b833a8a2b1cc428a478f869e2d8a3b4c77111ad1bfe3be8574870b0c4c1c2403396b600cc37f80dd03c118f630686e10c791aae355839313ed1b2e010800c8927153c25b84928d830f2417584448d7b23143e046918042008c5b1834f05120c942a7824e8ca324c432840c9819200c40de46518ee22a42272cb590d6e284c46386e109c9049e40c87ba81e7180c0794125824e049425a80f28a1308e427acb5d1b86142226dc0730c4111265ab813711cd10f65ad81a90a6d0c9e1938449087911765ad8731154a065422e8910874b254c26d42978a760a5a197c5db16320cfa138c78904e10a5e1a786ca851b1f5c4b880a88433173c1e486bc82ef0f2427a40bb95e21a42059c47d0019012644a804916ca02cc3068218816702cc0248b650b0a1b045b140b380922d9405988730d822d8a059c04916ca25745b44049874a01244b887d716b901260248b690d822d8a024c651112a030c44b827f0c1a0a3414b8b690dc225a4371883b16b22d5c1c08049110e2232024c1db16ae2d642a886bd0166076c024874d0afa2d72059c17709720cbc4a383c103c901265ac85510166072c05d8049026e24621d2c3a50c1a02a45ae43a5874a2da45b186c196ae1b845ac86c1048609045ae8895112e00b4000812b0e8a1fc21d2c3a501522d72328c7690c1a225444b8b630dc21b943738b5916ae19fc3a58b5d10921fc4328476996ba2da4578825c84332da44ae82188eaf2d8c24f833110b106563988aa503291bee29182f501f513f637d81d082cb13f4398816508e11d063b5846316b51cfe3e383471e291cee30583610d491cd646682d30af11c6e4f989fd0186122c006470f8662127c22246358efa252a28acb5b0c6a1452352c3d112651a6616d8051041500365ab82b9001a0742271c6990d4a138a2c9c3310b250a6e131829a8497092c1288b5a8113007c00c883b12ba02243a9470990320cca381c83d062a0dfa37fcb5b00661c720acc15b02b21aec3878b588c97073c338864a815f02bc6cd821b043a35dc6ba8bb91b3902ae0558b6488e71e8c23946db918e248a070c0e116b90b7e1a682de8327064c5b246d392a6203a087c10f126906f600881bc8317043c0c546a9903220022b0c56116b91a9e4b487408d3f030c38d42798da609e234dc88516ad113e2278b5888c70d3c231448d891a1cfa2a6c7d516d10b9e1738b6886df2b1c1b7423d897e08f4388433f96d20cfc2a6469196d2143c61784f489db0f5c276426992e609a2310c82110d50d8e1b186208cff0d94354441b92b2106a33bc8e5042919ce00e801904451916011801f044513a62ec843a88e71e1c110878502ba1632004ca15157a002205acab70c8902ce05980b509d10e763b48b64866f11cc19b4055874e01541ce41dd83ba2d6a327c77111f911665b1845906620e9a14dc29b07ed17761448b6305fa2e441d3459f96b614ec01d848900b20d3c38e86e9062206ea2c8c4f3175e13ba2c5c80b15e2143a2c1c3ff0209015e5ab8b5b0076015a190c1370b210c3e18783208aff0c4434d405f8a76017a2bcc89d182a22622b9caa500762d6a1c0c07f070114d65b1855b00a2130442c453389be04fc384452f96b614ec29b451f96d225a438144fd96ba202c5ae873111561772276c07f012909e617a827888e31cc45788a3a88bf0c94178443f8ee219fa20ec01700220a8c2ea8438882f2d8c19c83bb17220bf220acaa307dd10262d084d104290fde6c48b5b1aea134429943c190fa13a21d2c4b7035a000c29d869f069e2d8a186c9c9139a2dd2145c5d10ead09c647b872e84d32074368425d96d2200c58b82e8800718340018b5b16ba22020e4cb57006e04e407e41998dfe2d720c5c93504b904ce17a86d309f90426405810881772d643b281cb009204ca001c00316b902b60e88289064a093a048c53b0032006c476406f8efa15d2001c00316c5015e5ab871d0572165a00acb57041a184c15c800d810603fa001c60d1016015c0068b6516ae000c2ce858b0b3e127c0c5802d001e00540cc84450661015e5ac877d0ae90036037800d12d20f02006c60d101602b40068be30a9e124c07588a906622bcc03789690c1a2d5c18a880b0b3a162c2f985ff093e1dd402b8091088a271403a844d06d2122c3be80ff0186255202bc49f0662000c2ce858b0c16015c0e8802d008a025c05d870b0dc215e44f940ad96b21df42ba406f96ae))))) (q (q (q (ReplayFast.packedGroup 6 0x25742104275869a0caa136c89b16b109ae551837e811325a404442618b162da2128c47f0f4d08be1908b56842b2be43ac40c986a20322100c3cb070107e627d8b688247233404e812309c1046e1f68b6881eb121c0fc40238646008a078c0f510e603c407a811b00ae2da41308e93040208e4302860d0efa24c45518a908403080413185a7043608546e9887b0e1213d442242019242046c07a8cf104c6169c10d805716d209847498b590c4610246e982010e121c84328420180ae2da407880f502362d6467882630b4e086c311840910f60b4c05f81a90566098474982750a120ab43068931087d046e67882630b4e086c6ba867710f6080408d87fc84032d6468186bb049609b440b88448333284c3c489fe82372d6c46486e10c8503d667880f50ffa1df433440f59c0a098c2d3821b16b2340c31186bb081221ec10087fd0c3e09b412587371aed03c613185a7043636246c8840910f603d40788b6281eb3814100861f04da0c343fe857481e3098c2d3821b1b123644204887b0332094417f811b1a0203c41318d89045e1ecc0ac856901ea09ac6bb88ab0ec61b120ccc26d102e211208dc2630b4e086c6c48d910812374c43d838900ae2da407882ff04a20acc01d887304c6169c10d8d891b2210246e9887b04c23a4c39081990236245432c82ab1175046e5b288910b2e370c08d894906ea24c43be87c7128a2a421bac8450746233c32280f501da0dd21d1c2630b4e36246c88409102d0e2638484f510890dd66bb826a85ff098c2d3821b1b123644204887b061a09b440b884484a3098c2d3821b1b123644204887b0dc20c3413688171089066603582b30c1e11d40d882de81e333c413185a7043636246c8840910f62d6c6ba83f7115613443b1826d1b9e21140cc883516b2340c35d80f084632d6c4558514819f2d8c1a6823080af015c405873700ae38146bb821d0436002c6e18dd10b56080430f894904c6085202bcb6304c23a4c43e805705fe2d6c159803b019e12245ac81b70a760f4c38e8873101623243be825085ff015c5ac854a819f0984749893100ae2d645b2895d140a158c17f847f16ca2814498895d019e00ec159867b07710bfe5ad854a84a30d3c5ad853b09920176038805d094e0e2202bc2611d26015c5588af10e621d8c45585b10dfa1b9c37286b88477187c100411592622a4202bc0571aee087410d85ad1bb2098c10a868304ea13d4133405784c23a4c02b8d030d7635dc10e821b01ee085443d8b5b19e2094440b826d1089015e02b8b63069a2d6c32682b3017e1a6c08a811b08fe00ec17f837507560e8c14e81b104761fca02bcb5b056600ec05f83cd09162814612894501fa2d9408d811507de2d8c02b8b5a879b1dcc3708b630df22d9449883cd1175015e0db853b069e12bc02b433381ee169a136cdd31b9e12aa130c26d1c0a0984469821b04c6169a136c333043a086c0058dc31ba216ac136894904c619da384cdd90966220a1d0c8ab0ffa190410f43339aee098c2d3821b00160ccc5b18d7503521ffc47387ff1aea35dc1d080490e11239e5b4860d052d0cce46b8dd30b5609b44a484ab1b8a373c3fe8d7711560ccc370830c91a7002c2d58dc31ba121ee0058dd30b551a0e6e98de70d051ffe6bb82630b4e086c0058b5d1b8622ac6e885ab04da252443d86e10e0e201c404881f0ffd21ee20485a716b2340c35d8cf103d1188e5ac8d030d7607a21e3c3c70c4521ae55283ee8b5b376400585ad0b5612cc6e28dd09053207c54d4813813a0702397c2bf0566234a0d2c1a510f514b62968b5a8dc71b94095881f0e5d0b8e17082e313f9087e5ae8819162e087c21186e28feb1fc43948a4914751e965ac80bf059a2182339cb59017e04b2253cb5b062614ec40943798dc20de221acb570eca0ae404187f687bb173c1ee42f985f22da219dc7fd114e21aa014cd9b1b3a19cc3fa802885571e9441d8b68802f073c392833a8027005c007801316d20efc15540c5818a3a9c21a432b88fe20a212fc4a70ab2097a178c32b05e11af60a78135028e1df409586bc917f2c8445f48158e9a1d2c2e6c4b70b9911e640886c6882f105c5b140d9893603641e884788e8b030c439889885e71d1417941bd96d2255c40a402f8396135401781bc84632d8c24b823091cb11042b2809d0bb6218a46bcd8909a2225a1f6c3ed17c60bea172c61d05c91e860dc8af10f410a6e14d8432919f17541e483f2900320045ad48a58efa2afc54d489f865218722ddc77d0db90c366818b5916ae1aec11742b5861a3c320fcc2b50bee15040fc44958b763a9c759441d83960a8c24a4329893e026c194841c913b098c135489b80a2126c1ca47198e321e22235cabf0efa11aa2bac77d0ae9225e6c885a08a13187c13385091c0920de54884b681bb2d5c01d8489129a037237dc81f0f751906462864086d32d941b48a090df52076578881c854325841ed85628047008c00e8836834f2d6c49f81a703560a821bcc8c906f10aae5b4860b0c3a0aaa44ac8c7113d1cb62ad872c91131b541f74887903e2d8c0ed84010395221648488f311c5220e6f38dfc90fb24c420a448396d20f24241467982f619e2036caa300d90bf65b182fd073e1574411487396ae001a437c491088e23a2435c8b91149216649c892490a724ec3ab47a78912) (ReplayFast.packedGroup 6 0x28ec2c0879e822b016c5b18b59069a1d5a031cb6300b6125c198880b15e6018c08a8149111a10e404e817110162bcc08a85cb16262c1c46380090cd20e3c37087a308e6088445388ad09be063c507870d03ce0c5a0b8c35d0bae250c4b181db0442198a031cb5901d1016e5b18d77043a022c10d870916b612cc6ec80091f223c8412280e916b2231c7af805b10162bc444686e1118e2d5c5ad82b3035221cc198855b12ba1be42f7882d0b961cb401d84e5009a011c15180630f46207c2be874d10ba13ac47f80a5067224f2031c2a316ae2d6c01d82b30352041c0be870b01f6018c42082f70a86105c1b6893e80b72d94772805b1262105202dc34716b21b845ab82b310e63a9c198855b1ee23be474983b30076015c14c85bd129a370c06482031b9a17046f1857b119623643a88f051e321fec3ad8f790bca09447dd805b1f12181c3a48047098205c2128c72d0e79091640580e90aea2d620f3ca3d03422a620bbc2ab02ed05866f18323088613320a4c3db07be175a08ac9650bdd023604681e6819f229c43340098012014c067410996ae11fc18880c6819f2d8c2ad80ce801304542a58115001225c44b98160816b202c3c8400982921df408a8b5b101602d41bd81490efa0424581811500121b844058251048a229c4a587d511be1c321bdc37b035215d21bdcb5716ca12245b18b5b0e5e2fbc1acc46b08821d1449f425182122c0c57880090dc2202c37b88bd0c2611bc54e87f4816b0024370880b0169052608a814912e225cc0b0414996b604543708b5700a6202c3418b630ab6231c3be86170cba05244058b570dc22d8c46386170662156c01d84c1020e094449d837b00e20d642cc84d2829302a42cc83dd11521d343f8814889a722a4144414996c60cc42ad8b5b0dc22d5c01d84c1029227cc0ec881e866f1c540d3411596b203a205ac93109a6045405a8a0f0dee2a9c19b88a704891a3637085ef0f4613044f94683810a2da4341897112e605845ac80e88d07021405444f796d213dc31485db01b505863e4867102c119de5b4880b017519965b48b1704c1184e37086f70dde041c2b5881e842b282c10a46058dc222521aecb6307a60d722d9c3c905d61d4a1d5c17f077105265b1855b16ae2d9424485cf07921cb419882f70ede0eac144814906da16ca0d5c12b0af100ae0d5802a8a8b22b455087a8810b02140748b58810b021402984e596c6156c06786e106621304083830b0f461b841858b630ab6033c19886d5020e0ce43788bd105f913065b1833909821bc224ec7a30e09110e322868c850f21cc302414b87a209d207cc4b708c502160428b5901d102165b18b5716ca12240a58b5716ca1224042884f154a01b42b9831301f1021604285448297173c19886e10296213c552806d0ae60c4c0a4414b810a15120a4cb5b16ca0f245ab87fd118e1b6c30b871d1002078417581d108860a1c0a4849d115d03e65ad86e116ae12243fe88c70db6185c0f086130106129407c814b09c915163df87d1152d021625b846316b622ac55287310109065645388b910e21512065cb5b11561cc40658b5b0ee22a9439881951221155e16582b310e608e415644338aae10ca062c0c51dd910b66c8842c8c932c843244651835206bc2bc464d847213f4302464b91262a3a05bc80b016d14f625988ca810b2d6c3da8084873714f41cd462795462a422d8caf10d4d08fe11f85b0849b3a6c1264421899a155a1aecb6306b90e064ae842086bb1d5c396835c849b0e04126462380f611d2214cafd0852057221dc2ab13fd03a65b18331093e14d2069c0d301d210ea2d3c55d0a9e169a2e5c95d15cd16c61d987508b5b172c2e18b7288331b8420c43c396c6153c1e145ab873e249c2ae85a78efa2a3a236c93b091611b44fa4441957e208a1bace9b06e90fb602983ec887710ec5ed84408b17073c1108856845b2d6c455822c89df13ac5f084ee8ac71dac1b18b5a86570cac21387b30ad115563138b688a37156c028849b123514567c08a751f0513ee1d98b6289eb022c46b8d76892b0cc42ec849f1165124604d870e874736241d1424d849a3a9c757412d96b2126c096448785ee18542c944758192072a124cb5900960922238cb63075a12441d3445790d21f1443244518eee223a137ca4b04dd098e55284708117098c2d0808b1096227221fc77d083110ce5ae88b109650c263058308885b168437680f68857153c2c840a18a5e02843a7440996c613543ab43f796c60cc42aa420f8c26114422b820e87db01443e943d38b9e0cc428d423196b62ac411843c38662127c1e143cd8fc62d6a1e1cb6309aa0f0c0e542318cca08c2123c051048d0f2e4628862871f1b841c743b98aa2246207bc0f70b42022c42587ec87470ccc6c8808b11ae35dc3f6423b864613342688d768017002c10d85ab0e1208ea0f4c33303d10936765824c87373b2c39340819d9602021c4c82509290e064128eb486ff1c5c24a43758e2e3ad2133cdfb04cd02be0578dd28437086c6e9400b8436002a125c24b08590cae12584328647092c6e7426384c610aa190c2630b4d03de07b842a863723a4472430d910a073a172c3db063500d60d48034851b0a345b4412585ca2da200bc39b002d036630780d8823f047c092410f8db2192a070c10f01c10bce3b082f285ff)) (q (ReplayFast.packedGroup 6 0x32c031408996ca02243f0849d118a15e2065c6e70f121b8a063c009016e2da45b18b59018e03e4024860d0831031e5ad800916b2284c05b8b69005e0234042409791560afc244894f010618fa049c60d109102261c886d280931b845098785151a1e1c3c489f2806b2d6c4558731154a1dc428b832d157e1ec4452890b07222024321402f96b21b842274009801200d425b8b690126152c0448b5b16ae0acc0038009006a12dc5b4880b09760bbc5b280ef16c62d5c0448009006a12dc5b4880b05de2d9400384b909762d6c01780c70386024c578888d0c5220ec12e88c70d060cc40658049012e0ba4081888b06622c1c589897112e620ec15982ad00ce1c2c21c849f09ba137c42e857d07261aac42d818c820702240048035096e2da44058b5b012618a44b889730092088409340ef891200ec5ad853b05b20d6c0d340cb80fe2d6c1598007009215440e1828305aa0b0c19a864702461afc08181550896186c17583bd03c5031e00485250069025e01a8009096e2da4405862912e225cc1778b6501122d6c5ab82b3012612e425d89ed08fa11440878301007a075406340938112002401a84bb09722d643ec82d3012d00d601a880b15e2024c065403581de002401a8b650ed62d8a01acb6916ae00d400480890ffa05c406587a10482090c1688b63078e11d20b8c0350012118c5b140ef806a00245ad846316c5024e01a800908c62d8a01ac0350012022430680ee806b0024044860d01260024044860d006a176c2054093905a2d9201ac00916b614ec044827f0c1a2da40498551053e070c01a80090112070c5ab81ef0a5d00d606d8b57014200ec4a6803481df22ac5b4880b051a190204bcb5916c6102404b824681bf18ec25140c9832228fa04cc5db0b9e2412049c0030cc902363fe88c70c790226030800907ee2d62026c5390919011e3fe88c70c2d0026004892116b2214c435400996c600245b48047009a2d940468099157e1df40238b63011a2d6c0d4804d16ca2a3c3cb809301110266104872d097a188c5ab4093926e230a046c04716c62d5c48180618efa1062026c04d0dc2011c5ad8b6300122da43fe830b0db6231c030887304722d5c2ab8617013216541f083e3041200ec23a80c903b6060c172881f0b0228545078afd0a8a0a84245867b0a8e02340494099809a011c5ad806100122da45b18b570dc2231c3fe8617059621cc36d85d50132013441e87ba81330824396855b0662062425e880f09de00ec23a81af0d8602640e880ef0ea5023655b866c80c30134370843e809b2d8c023890316ad011e0238b65031e01344398b5716b606ac0b8404d82e21ff42ba404796b605c437088c70ffa2d5c30b80df0c323d7c0048b69031e173c5b183310ab61cb47b88d77043a3ef47c88ef90616022c10d870900c23c8475381eb10e6011c01d81e6808f3b8c1d980f1007613942de804d008e080c15186c30c0e023474981af054a17042bd82370eb61fec78c8f050ea223642848205055907ae0b887fd0ae906be0bf80a5814a13ba046caa3120219644ad842904421c4a030c00916d22d8c5ab841f031e2d8c0048b6907b6173c24b817116b61b8446387fd16ae185c30c83310ab619a40be850b0f0a0234108820d00c212642d581eb09d5037e5ad8171031e2d5c06f8b65035e21cc0d541af82e21ff42ba41ab80122da45b188c70ffa1b8430c86170076094402683510d2d037e0d58b5b02e21b8446387fd031e00245b48b630e5a2d5c30b86190b9e0cc418581af10e6180c2fb803b09ca013415186c30daa2d6c01d88730dc20cc42ad810706721c2c35f820f045209141c683c10efa037a122c2f706ce1e4a0f3c401053211d20d7c17103562d6c37088c70ffa063c0048b6916c61cb45ab86170c32173c198855b0cd205f42858785020e02340ae833904220834346804d03d60a8c24c84ee835705c43fe800916d2183c2ba408d96b60c2c57e81cf11f200ec046418f831e2d6c5ab82b316c621cc004803b03562d94244829901f60324241840d00da18d20d5c171107a1eea0cdc497069a11ea0c7c1710ffa15d20bec143028a1e1c35940b38042007c00c8b57018202ca0b8cb5901d1010e1d8804282931ef428a8b74822b12fc0bd409395fa228c1fa405b812611343a9400980122d6c455880b00b62d8c5ab89030dc21c1a004cb6300b62d5c481880b001206a42ba40098efa016c405800916c62d5c481872f022a122401d80890ed209e443980fa81132d5c3e0848912061cbc4648358801304545b1805b0bb21df45ab89030012202c37087750112240c39684010c4615d2044c0a904c202240a481a90ae905264058af102ee06242ad85d9066213ac481872f101e09bc131855b0312203c01d85d91206029446483f303a20ce431b8326822b04545b28380822b2d945ab805b16c60454104880b121a16642d282870ae904564818b56816308840d5405b80b624845ac86570161018e3be86fc80b7016c211879702bd016e5ab8b5b16c6202c2ad833100b6125c03181a905662bc4410888d12822d6c01d85dd014a05fc275406396c6016c24b833116b60024405806316ca0f1408a8af1111a1ab421c861b013a03a457888c716b6202c334838f0dc21e143c381af057e229c45684e109be0c040cd89e915ce0c5c2638a990342) (q (ReplayFast.packedGroup 6 0x2a943b38a96825f0c8427a412d96d225c42b6412780761f3a091c65311f21172074c3150e622bc4483402f805e22c2045c0e9011504867c8842e823f3d7c344410f940e22d42894109869211842328b7282072d64060812c81f3007c36540ef803e0084059871a81d31bb444b40df812e039a06cc3910f06207a06bcf0109f61312046c0f70dda0232068cf1503e1033e2c78f8681971d6c2f040c79e0a1722058cf051e35028e7de85e681333ef42d140979f7a09f2049c9f3032e27d2008c011086901260ab8048810b1ff40674051900616c2026c1350461010e090811e806b17cc026402f802a092a015c23f16c5005604583228013010c01a80090cee005401785f100a22d8c1b1808515fa11fc01d809302f2106c0158aa1153a2a14036831513e224dc49c881f0af2230c0ed88bd0e5e11a408488ea805700240428093083600ac0218051126e24e424e881f118616bc39487f114860fea049c009002a010c0288b63010a00bc5ac82db04da27c449b8939013a230c153832d103d02360f485a0810b00d400a80090cee00bc2f88085011a030c21f408d811a2a8c01a8015154a213c2b98b6508fa014449d8a85010a069c39788071012207a046c02b00862afc3be8a96810b0054004802b0cee2d941e8847d16c6014449d8043006a2d64060893112662afc4f8893712720c24461803b0c6a213c542833680a300ac3dd8042808f0c44036402f805e010c2118009008e00ac3dd8042808f1f8440f402f8086108c3fe8035002a00245b2808d118e1adc316802f0dc227b440f80470a3a00ec418869f052100be004808d008600ac00a8b65084619dc049802f0c1e05f43fe86b7118e18b40bc8a130dc218140cc8719115a20c4417892f0cda162c0ce890f117d00be0048677010a2d8c00a8a1300a200ba049ca9d156e2a62046c015001219dc5b2847d16b2023449d8b6301b216d2046c02b0f76010a028c14b0ced010e00a80090086284c02880c108ee1a0c0174051808600d43708047118e002435b8a130ffa005433b869b0a661a0c30785748087023400487fd002a2d8c1a680350cee2d64060849b0086146c04985f50c022d64028855b0662026409783a903a20eb41d7817f059213fc27540938012023433b87e112a60054060834d08fe156c01a83630fbe0b7c1f381db118a212440f8843040e1634058408f84061712046c7fd011a1b840048a1316c600545b2847d0cee231c35b877d069a15d437a80d90d060fa2046cb5901d10226206833c80df35dc0454035806a00ae00a80090056182c33b402b80de2d640048683005501be037801516c6002404485630e82130c16f408996d22c640de406f802a00245b28b6300de2d64341802a80df0d84352851e8093056c13b4015802a21f400a85bb00de0054004804901121b843b981c716d2259c4b580970fd102260378b63009206245ac805105b6022425b809708be0ee404686b4811301245ac82db16c6014403781890aa200245b4880b15e225a427b83b9011e127c1ca404980de0054004851f0ffa23140248a130dc21adc30b81c7122a259c4b58b6501be183427e80850a66165c05e803d03f901263be80890dca1b9c46287fd002a08540048aa3126202f40fd878910b618c454d87cb1586188414980490cd902265b18b5900a201bc33f80090a3e12dc46287fd002a185c35a84fd05a624c404980890f8e0d7c1ea889109160c3c11783ab0019025e306864c811b1b840618860811324c455187fd042a00245b2863315fa24044a983a50bda230432c8a0d142226544cb89990dce163422b82210cfa19b454d81a1147d01be00a8b5b11561cc449887710a5a1edc3124049940627f201ac77d16b62a941e687b7152d005600487fd009200ec462877d017a1d1400a86d507221f843c18715058d005601a877d00122a3c3e8806f006a1df45478ac315722afc3db87cb16c6156c3fe88c50e8a02f402480090cee00545b28afd12a61514044812b0b1a081c29a8339060627f42648a01027e19b40ca862105c611a40c48b0d0a5229d427740898012254c3fe877d118a1d1435a833b020e24741718a130cea2c3443b87ae80df2d64015ca13005d00563be8a8f157e2d8c2ad87fd118a1d1405e803b001219dc24484c900561b9c37283ef109e2a9403683150626238c15c8015040e05fc21e84ef109a028c0ee402b827604f4200802b00a2156c01d86b50e2a194439a80f510360a6439e86030c2a061427c868b0416084c2d640498ffa00d45ad88ab0ee22a941e680bd0c821edc3674035801219dc01a8b6301f218340248051069e06b429d803b0aa200243fe8881118a1d0c35e86d500de1df405e88a10e8a1e24426872b0e3a24fc0fa830301ad00d6024803501122d8c04b860d0119025e02887fd16b622ac2a8877d154a0f3404b8185118a22841698526812f12dc3be8b5b154a0f343b58b6508021ff40ff800903960a3c03f808d08aa0344197809d118a1eb4431408d91022d6a044cb5b0386220201acb5b115600d425b804903fe15440c48b630ed60bc43b18b6509da06fc0e58699047a1f9c2b84049801219dc5b18b590012022407c80490c1a1062044cb5b00122d64509802f011a021201ac009016e2da45b180c7006a03e43068423011206b429d803b069e00243748097062a) (ReplayFast.packedGroup 6 0x3240a1814702a6005a064cb6500c61df44968087954a2bf439885a9115624e440f88c30ad6059c41f4079809200fc5b48b6316b2026c16685d104720f4c19880d5093e185427481c10ce60a2c0c3807880c72d640248b690ba208e45b2860d096e1c841578b5b1156018c0a388070e4a048c350883e80c72d640248b690e422d6c45582390ba212dc5b2860d055e2a9439885a90256018a01fc0d700122afc3be8b6516d2021c370879701ee2d6c06484bd151e1f5c49b8afd065a230c0ae86fb03b2138c3cc803e8193002406b8087157e1e5c07b8b5b0dc21df40248b6515fa0cb43eb815d0df62024271803f0362032201fcb5b00760acc4648abf0efa077c29b858101c60aa40e9803f046903de3708abf0ba6082449b864a810f01245ac808716c5035e5b4860d01ae1b843c78b63035e2d6c2e9832d1012143206bcb6900922d940048b590e422d6c06b40c996d208e414e8344810f0b3455f877d118a04a43a583ec80932d943fe88c5010e2d6c3b188ab15fa1cc4024862f017a2a943738391025605741e688f90b1a032434a40d7918a1ff431786e50dce22ac3b1874b157e058c17687e50fb6207c0ae88a506821e2c2b040878ffa12cc6ec8ee316ca03c40048d8904621df4678812f0116220c0438b591a021b8418589210e0e0cec5b18ea71aee22b41d9889d01ee232c05e86d510aa08540838ab915863dc45098a0f16ea3be40a483d91ebe08342bb8dc302b102764198144810f08c43be803b05662d9405f8afd0a8a02f45b1808706861f844a981eb0daa215455c809d02560cec3e3846909160da418a806d07dd027655c81eb16ca254c2a28afd03c623e409f83690f1a0e640ca408796c601ac05f877d00760acc46287fd16d20f4c2e783310086185404e855d157e0774315839705560f84151807d0f32021c11b862f00c6077c2a084f9033e122c1b8846d0e8d02765b1806b16d20f4c30a849f0b9e2bf405f877d118a1ff442a856b0616059c04e841d048206c40bd80d70e9a21440b440d7893e208c1f680d7042d08de372888884632da45b1811481130fc4044422f96b61e6401d82b3157e1a4c33088230fae014c2fc876c84570c2c208806d1111078e5b2846701fa122c0f1422596ca254c49b858d11f2267c1b442218aba0cc42e785670c2a18ac2c98257038105b6527861502da1c4210dc84f091601c4019420d9e4216f401580c70cd6083210ccf21011e1dec1064037827200da10bc4af07c9085655f830b11c108362bd820c806f00dc1d88794838b2d6468186bb0389058634e814481af05845ac40b19dc609343478ee301ae02c2109c953126207ec1d289950b19083e1078b5a831f1eac26d414d825e36240a6818e823b24c408e41e596b207943af42019a060e8c6c48929031d019e408888d00ce08020c7c18f0d9212b20accd890fda0a6c0ac832a81ef03dc15b84ac84230cc4437420f8cce14620b8c04d04e105860988171045503de68080f702c22d62045c08b015d07fe0ff80ae83330d1c77c868f005606620cbc58902e6065a105ca1106dd035616680d48073173c5b180f507921fbc021803883330664262820a82bf1e5c0af420d8bbe1fec31c80a303ea025c073420b8ff63c0420787cd01bd01e603c826481e7156407942099192230c3174023844e088c129802281e70b3c07942058b260a8a101cb630a920ebc1d341f1850207c20ebc9c1137a1e3428041218bc604840eb40cb873613141018173019502061a3808083af03940eb80e683e307c409081d7042e03947af80ce82d30e2c0b441fd9f0a07f2101c347011d032e2bd87fb0195047e3fd817901bf09ec2f180a301ce025c08f81208023004407340cb8c72032c04c81f501bd004631c81f5012d003e00f800f0021022e190808b025d07fe1d18333085904867c5812083fb3e2c21b40999f1202620f9cf8903e507d67c4812083e33d947ba40e59f220392051cf910145075e7c8859a818f080c06341a990fe17020d3c87f0b89020604085c4802b0054255419d899a12aa034c1d716c500be034802e81df1b540ce40738ffa01ca00cc01901dd051622d81a882831ee42c540438c06010a08ac60d034d03e600c80f8821f12dc496408d9552043a026c145009901a6046823a80870b5c021403996c601ac200821907a61d7c24f83310f32072c22684470896045414481d1044a011401c8069073e050425a41ef95d22c1457341eb958609620f4c4b70b9e0f241aa82f883cf06ec14b41e396ca2bf414a41dd96c60cc424f855d072e071c1e08bd10932011417e41c7878211620d3c4b7034d070e2b783e4837f12dc5b183d30652153c0dec593078506be25b86cc83572a740d541ad83460d1c06841ab957220a2084c313021106a63818522811b023409741a7869e1b320d0c093062d035606a8b58833b02f4186415f817a057a033c0670a0d066677c83470cd5065e1a38284832313ec3a8418f802a378a0c6c5d906ca13540c3847883132da44018af1017a24920c2cb6905d205dc351402f886613441b98d77005d060e35788750f3901ce590874b118a01ca0bfc5b70b8e046a0becb590706181c16281410e6505e62c4873e82e70d1c3bd40ad815a2d8a06ac0d5049105c646683ec82b706941da41579196099c0b98569084d055655283068297)))) (q (q (ReplayFast.packedGroup 6 0x2d8c198849715e2200c46881890bae22340c287810dbe19c438989e708720444020c58300d900fe00280250c1e2da405d880280730014012860f16b61844019402596c60014066841f033620b45b2401782fe2da2003cb651dca13140cb4005800e00143be8abf16c621cc1d082ff16b62d943eb815f09122d6c01d82b3036e028400b4005800e202c02082b300762d8c439802515e62574023804b00d60174198849f0d0a043443e803907a61854032804f09160014010856f05820eda002c009000e01041598b6310e600ec012804700960174579880b12ba1a14086887d00d60f4c30a833100c6127c032804f090a122c2478f5f1e4200e477183b300ae3a9c2de8ef91d263624678808b0e1212cc35d8dd90efa1f54002895d15e6202c57385450efa1b8405a803e800b080446588d90ea2031c2bd80491aee23140218f7102fa0a242ef82fd008a0a940e8866b000a1fec31c81f503e6039c0728f850d121f3478084c50d1e15dc0e282270e72094c375816e809f00ec0e4807101fa127c198877d0512074417e804f021624ec069838680cb012430a877d078215740da88550e3a15ac0d8881280c71c7c194859d08a501760038050809f0c942d383ef09e603ac036404b800e01045b18025008e2574579877d10162d643708707016a22b457387d5007f257401f81a0808f202c08a810c804b2d8c3be80410566001c4058b6509120094578888d008e012c0038050809700e41988177015204b42b2897303f61c4c25283ff00d9011e003804105662d8c5b28025008e2bc4244887300762d64148894d0532165c05e8269103e0fbc427806d06220c4c3cc88f50cbd011e2a58279094a2d62012cb6509122d8c439804100760acc29d81b7008e01045b181150cee001c2a5802516b1011e38e80168083001c5ad876302c900fe18586d480671d9c5528713031100960038b63004a127c198876715e2200c1798859111a05dc03381dd02a9009e198849f0385008e345842b0302244a00bc1e1069e017407e400d8e622d945588a051202083c0c9400780962d6c01d82b3008e003400b848916d2001c5b18401066200fc03d879900c6008c43e80330aba01e40328385004d008e0318b69002e2d8c200804b16b600fc03d87990662001c2e783c900760acc00688c90dc2122424a805b0046157403c806505120eec12a892b099616cc3a9815100820414201848280470024023801716c62da40258b5b01ea173c01f83c900b603cc1088023092a34041d18d8903fe35dc3f6819d1df2018c7b8840100f61e6411c8ea701e20ecc2de8007068e00ec159877d001a1b842448f21151e208c4988939126e0e1474988c31b86108429e88d903520e8c6c481ff0fda06746e184210a7a00ec148848901f633c44118a8f07662da442a822b0d621b4477289e50332013c07086150cf21cf2013cb6301fa253414481d1004e1dba019cb630efa2a3c4118939126e230c148894d02ea24dc49888870b5e213c019406583020292031cb69002e011c5b1840100962d6c01f807b0f32001c01d82b30efa2afc2dd882308d61c7406e8228807f005c003804b16b600ec159877d001a232437084890ffa02f42648291007e284c35b87830f3619c4299403f802e1224006804700122d8c0258b5b0566001c01d80fb053208ac7728dd91b8633c40978655129a35dc6c4889d011625240ab877d11921ff4264803f1ee212cc75380f1076616f41a38b691e423be408e8039123e3a4c680819902b215da025c00d008e1b842e988071012207c3be892c808f00343708b6901da2d6c08a8b62801b005c5ac8b630012011c3be8b69080202fc24487fd118a02f40248b5b056600ec07a803900d6224426484490fde0a64148873d0c2a04ec01f879901b205ec5478289001a0c94025855d0c0613e408484ef0a7e1092025c13b027a02fc5b4833f0b86206c25a8113022e0e7a024c8c50ffa2a9411b862e808f005c5ac8b6316d2183401281e8807f23143be84890c6a011c11740258096073200bc0bd16ca005c012881f061500965b2801716c62da40328b5b022a0acc031855d10e61b8401f8049020e0ce4509833109822da45b1855d0662159c03c8b6316b600ec5b48b65061608840ea802511ba236c10d83ee80f30d4424340658012018c561855d16ca005c5b1887311921b8401f804916d217443be808d0ba6202440f810f020e0ce45098a0f01e60cc431588a90b2613042b3874d00a60bdc3ee81c7077611c4101831f05460a8414481f70062122c158807080c7018c0a1814702a607ea031cb65002e2d8c5b4877d1242018c40f830a80c72d6c08a8a8e802f02f45b28b69002e2bf45b18b5b16b200ec159807912a602fc3be80c900c620dc0328b6515fa08940954065820e27d4245806d062a266c1b4406396ca01e44a98049007e2d64031801716b62da406a855d16c61e94064854515fa2b0c55c803b056602fc2e8877d01ae196404989f5123a122c33980fd01f601940c084f1067619b4282878d0ef22dd2032c13b027a2d8c035803b16d2174414482b9015a0c9406d834b0b22061c07581cb06fa01942a081250c06094a06bcb6512a62bf409583ef11f216340f18369040e1c8c3408995078207444fe80eb091601b206ac07900c61df454780bd01932d9440f87e0802f) (ReplayFast.packedGroup 6 0xd3c00d849f16ca1d2c46287fd065a2bf436a81fb02ba163447c81e3040e0da434081ed0635007e002806116b21af43be801f10a9008600288c50ffa1df40308b590d7a1d0c042857911022d6c426803b16c6008401780370ffa23143be8745017a2bf442a82370daa07ec0ae8ac30b1a23e41b4849f0b9e16fc4154037800a01845ac88c50efa15e43fe88a116c612244a78411006701b411b402f8042001446287fd0efa2284456806116b21af43a180850af222045ad884d00762d8c00f84b70a9e1ff4462877d0e8a02f457e86d503f606ac0ae88f90b1a078c1b482070d0200a4249849f0b9e22a424c402983d611a2010cf71000a381400180091b12220403780af0e12187c74984b300c237643fe877d19e22d6435d820111620dd4078837f1a0623142bc8b5b109a22845b18745007635dc1d98b651dca122400f84490b2e253c0c88f5f1b8604f411b829b1d4e01b4218868f06260ffc06283b50102088c78681730b1206b40d1827300520a1413d401f800a22045b188c50ffa2284426894f010601fc2cf401d89f6131200dc64912a6188416e8831013900561058953157e1df431a8afd065a15145478823109e075c0b0881e800f1b9419686fa800700140308b59002a1df40038003065a24345b1855f040e23142bc86e7072204ac0ae858c802b000c0038005065a136409586b4801f025c07340078066000c5b180050012001c0308b591176254c2588d891a0607fc35d877d07663dc40078ee301e23a4c7028f5f0a8a3a9c2de801b12760d3441187fd15722b0c678885f006224a41718d770a2a005430f88d90ea20864262868f1b8600ba00dc7fd000a000c003803316d217443be8b6300c22d6445d800f003a2d8c1d9800f1dc6001400380091d4e3a4c702806116b21aec6818cf11b1207fc0188d77002a187c46c875101e216f400188bb0962069c7af80331ee2006c00f86450c0e062c34784c50ef609cc2ef80a301ce025c0fa8639050a16241da8dc30349007601b801d004202b40da8481092100de002806116b200dc4a982b9007200fc06186b4807f00143be8061007621844668899114217a437282bf03c607ea01cc06116b2127c1f2403796b600c44038087002100ce001800f16c6001c002806116b222ec4a9877d1016217c57980310176151457387d503de2c4423480ab05c20c54290811905ea02541988079079e18542c985fa8053034434481211f0a033c7c08f830502140c79082750c0200a2003cb63000a00e40028b6300c22d640198b690ba212dc01b867f0a9e0d3c348849f066212442c988a907ca093c03a82b9012a209c1b580070d6900e645d806116b100ce00280610efa202c42f800312a618a457985d916b22d8c57380bb0a8a07bc58880330d8e26e43a6856b0fe206ac40f82e2806f00145ad88808067182c13a402981823e047c1850505721a6c15e82bb0705005e77c80b0801f003c3fe40118efa24b45ad400f80062d8c002806116b2003c5b485d10022253c2038490802300143be88a11189003e002800316c601845ac88bb0d51001e06180fe80070014001877d000e2afc1968a8f0722142a003c00516c6000c00b800f00c23dc4003800500061df401888071012207c49640079aee00140048d891a061fb407883b31d4e16f45b28f5f007607fc5ac86bb09123b947498e0519e200546e1861f005e2364126868f005213140408f2102e60d3408180b304e60e141118607034a177c1da80a3000e0042014c7ed0ea23a9c749802f0d1e131404080cb02e615ec014815b023d00c6455877d0bd60c74496839102961f0c1a94017800a2d6c440400f800a2d8c0308b5910162bc445d875480072d8c1a78b65000a005c01886e90006003c0308b58801f2da42ea867f0eba13b444f83fd077e0bea001c00500062d8c5b28031069e1ba400b880b103a016c0078b590eba0ffc4a788b7043d00c65ad80050006008e1968022802f001400b806116b1005e5b28b63069e00c45ad86e9062200ec02f8489000602dc5b48035012213b433f81bb0c3a005c01985ff024e0aec2538083094900ce1888b6916b619fc30e801709da0efc0dd83af075a00d401d834f0a6220342a9825b07fa103401940318006001419680238a1a04d40a786e50c9d000e0018b6311762d64002877d0831003e00286e111920d3c244880b0a96128445b8b5b0efe0afc01d8091094e1ba2001cb6316ca15fc1a78489000a000c5b485d1096e003c2ff85f300460014440402396b600ec29d86e90efa017c20c83ad075e2d64276867f005a1874053811b011201641fe80b8801f2da425b85d116ca2d8c2bf834f091200143be854d00ee0b9c423812503ce06e42dc803116b61cc45528385115604cc1e688a106f21f9c4668b59006e003c12f8765004613e43fb4003901625a401c80030aa900e6002880b12d218a45b1854f16ca15fc1a786ff16b200e45b28b63069e1df407486e902c900e65ad853109da02ea019c0b90576129a012c4e707661312002c005004a183c5b4803312ba1612019c00508fe00943078b690c1217f430880cd16ca00e45ac8b63069a126c01982b300762bc41988803017a061442c820308960fbc36b804080670014012860f0c222d6c019403996ca001423f80250c1e2da430880cd00720acc01d803f078a)) (q (ReplayFast.packedGroup 5 0x10ec009809511e21112000c5d500222d94001895312020e744e28001096e2d8c33f84910a9e0812008c0110b76000a008cb6301361754276849f0b9a06342a7833103020154360400d92a623ea003c32d04e100060018b5b045a1d8c003809b0baa00145ad8763118a22ac4508809100e202c37980030792046c182804d16c605c401e81cf093e17340008331092206040c386c107f2100c080400796ca254c0064003800600540028011157e1df435e8855000a00243be8011157e001c4408b5b0ffa1f5c01d88c511420afc0308b5916c61d1400182ab0cc2014c3a587db07920f8c1f0849f16ca06ec098872b0e3a01641ab848b15fa05ba00acb69107602a2003c00500221df400a88c5000e15e200ac003002a0f8c002806116b22d8c00b83e1005a076c33f889f03760f245b2896100221df457e88c50af20e4409588f90a5605b200ac017007600445b1800500360054002806116b2004455f8b630efa000c244832d0c6a208c547879704d624dc1c883f11186253c26b401596ca1df426c80150f2e230c42f401b80062d8c00b800500c22d6400d8b6500220cb426c812b0d69006e33f83d707aa00d41df861d0036154c0174017802200140118b5a802300440018b69107602a2008c0110966001470280091bb200840308b590d7633c410088b111022d6c01d877d118a1ff445088ad057e3a4c0788d891a0607fc384861f06fe35dc5b18745010a1af43a1800305563c847b880bd03f606ac0008017000a1df446287fd11420afc4408b5b16c61d1432d806116b2000c24483d7129e03e41f8859f0065005e5b28ee303c6007c57e88f9049a04e409b8ef907a60da40638607005221547538ac30d1e005c25484cf003a1fec2b48f01081e21e43e685df076a037c13d85870b3a07c2014cb5b005a173403e81b2803f2d9457e88f900520da2008c00500c22d645b1877d0062004446285790dca127c19883d310aa15741108079079d004601b8afd002200ec002877d00060f2400f88c50af21b9437387fd109a08940fd403780060f245b24031802200140308b5900062d8c2a784b70cfe0812017c67f069e0f5c1ea80350a6218742ff801a80232d6c002801116c60014030800316b212dc2a7802e802300c44038809103e0042017c3e307c206f2010c3db0005003e04c81fd001d007e00280c3118a15e200dc67f0a7600ec1a783d709120f54374828f00be06ec1f883eb075a0ebc05c816b00b1000e00287fd0e86062400286bd0efa008455f8855000a0024001888116b601843fe877d16b2008455f801f16ca23142bc87d702c61d2c45086bd0e8621345b187450076) (q (ReplayFast.packedGroup 4 0xc4808a050002001446287fd0e861df42dd8aa3046623544508493069e1a44214866f0a0a173c0134007800e16ec001400780020f24002888116b623143fe85cf0efa21345b185cd0926027c20c874503c900060028009000223143fe80030686001c3a58b21063218840c188c50ffa1df40b187eb11421d0c039882f028223bc28840078006002c3be8006801724c43be8626800f001c5b180010ffa000c0058b65001a0e92005c005001200044408d7719e201845ac86bb1a0638146ec8d890ffa231435e874301de000c1bb801310f22d6c45088a7115a24c44268b630e8a22440fd8967002207ac42d82b51d4e014410e812f0016022c384861f096605344588389000e3c847af800f1dca2814109803b05222012007cf710056023c2bd85df004a05cc3fd8639001e1a240bc8dc300d1004e6ce8687031d004638080190c0d003640a89b113660f2a003c003001a2d8c00288c50ffa1df4030874510da2d6439d8006801b1df44988626800f00143fe88c50efa228445680850e8622045ad884d0d7a000c49881fb0076216c00f40018002000c3be87c080030014000806116b100063be800100061b740df40018002000c0088b6512a624041ce899b133e026c2ea89c5140a101417a8633065a02dc0038b6308260e4c0ea849f001a) (ReplayFast.packedGroup 2 0x300022d72001c00316d100060008b568007231440c800316ba2d5c00080050e8607e4287897112e60c0431d87f910722282001cb5d00062d5c60d8005025a1554228874312e6073a001cb5716ba000600180010efa24c43134001800a00040308b5880032d8c0038b6515fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082408004000088080001000000000000090008020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082408004000088080001000000000000090008020000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082408004000088080001000000000000090008020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 87, 100, 103, 156, 175, 183, 187, 206, 219, 226, 229, 235, 250] 0x400082408004000088080001000000000000090008020000010000000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
