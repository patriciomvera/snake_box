import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1a432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1da2b45582d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b435865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x19222424809)) (.fork (leaf 0x1422744c821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae31c61847)) (.fork (leaf 0xf21a433865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb7d68236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb215c2a853)) (.fork (leaf 0x10d1a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11518f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x124818)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a31461845)) (.fork (leaf 0xee1a433827) (leaf 0x129822))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3ac728e3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d638c658ab)) (.fork (leaf 0x19e27c4888f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x122814)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6d05a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1762b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a625c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdd5b324a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d432835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0x130830))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1c629451883) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1181e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcbd9031e)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbcd722e2)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xea1cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da394668ad)) (.fork (leaf 0x16228448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12589a)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b452825) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4780f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x123816)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea394628a5)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045c8a1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x17e2ec5b8b3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1b43582d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc9d8c240)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5)) (.fork (leaf 0x17a2744a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb9d6c236)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a453889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224447889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a32462845)) (.fork (leaf 0xee19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3384f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10615d) (leaf 0xd1d9c244)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc2d7e23c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762b45582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdf5b724c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678cb)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1942682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x10e18d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcdd94242)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac71863)) (.fork (leaf 0x2022043c841) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11d88a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea35462855)) (.fork (leaf 0xee1cc31833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12e25449883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2744d895) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb5d64234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xd55a3246)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc658523e)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe25bd24e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 10 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1141bf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1da2f4568a5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x120810)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xd219c32829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x102a03) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb8d6a236)) (leaf 0x360300588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c2b853)) (.fork (leaf 0x15229c52889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd7da8248)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa334648c5)) (.fork (leaf 0xee1bc33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d638c5586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xd0d9a244)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x79072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca38c52865)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11e80c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39853) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12681c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c31847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b22644a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43284d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1c62ac51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a2744680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121892)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5702e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043c871) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbdd742e6)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61dc39833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c440871)) (.fork (leaf 0x1d22c454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3945686d)) (.fork (leaf 0x1a22c448889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43a869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb4d62234)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xee19c2b847)) (.fork (leaf 0x10f1a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd45a1246)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61ac3182b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x11f80e)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc5582b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12781e)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1cc2a835) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba354668c5)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b43584d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629451883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434867) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021f43685d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbbd702de)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635469853)) (.fork (leaf 0xf61d439833) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16224446889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd9dac248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd259d338)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x19224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x105159) (leaf 0xc357f2fc)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdfdb824c)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1941a825)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19e2444788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d6334658c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x6704e)) (.fork (leaf 0x17e2844f88f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394718c5)) (.fork (leaf 0x12622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xbfd782ee)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc31853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16625449883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdcdb224a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ea1b)) (.fork (leaf 0x1422744a88d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb6d66234)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11018f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4346)) (leaf 0x1171b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19626c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc758723e)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d439855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a472869)) (.fork (leaf 0x13a2444688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc8589310)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2844e88d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb8569236)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c434851) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1161a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x124898)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3cc728e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x122894)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x72064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea39471865)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc157b2f4)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61cc29833) (leaf 0x134838))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be35c678c7)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15629c51883) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3b47586b)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x121812)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5602c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235469855)) (.fork (leaf 0x1e61d439863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee1cc33863)) (.fork (leaf 0x1722c454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3946686d)) (.fork (leaf 0x1a228448889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdb5af24a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x106a0b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb4561234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0xde19c2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde19c27847)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x123896)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea39462865)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc4d82302)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x390360680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1ac2682d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xea1541a815)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239464869)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x85)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xba56d236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238440861)) (.fork (leaf 0x1d22a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca354648c5)) (.fork (leaf 0xce18c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb255d2b8)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd1d9c336)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc357f23c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdf5b736c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b859)) (.fork (leaf 0xea1942a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b43284d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x10f18d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x6604c)) (.fork (leaf 0x14227c4d897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x20220430841) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbf57723a)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23bc758af)) (.fork (leaf 0x13625449883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xb6565234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233464851)) (.fork (leaf 0x1021c43786d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10d18f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd5da4246)) (leaf 0x10e1b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12222408809)) (.fork (leaf 0x14227c4c821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc6d8623e)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc32855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1da2f45682d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x120890)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d875) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb956b236)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a453889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16224447889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb155b2b4)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a29451825) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10215d) (leaf 0xd159b244)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac2582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x18628c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11e88c)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec39833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdedb624c)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac668cb)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcd593242)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5b036)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043c861) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11d80a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1d22e454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10e1c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2744d895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb5563234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1a233c48851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd4da2246)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec35863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x11f88e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12789e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394668c5)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629451883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcb58f240)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x87)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbc5712e0)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1cc32863)) (.fork (leaf 0x1722a452889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12581a)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa33462845)) (.fork (leaf 0xee19c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e27c4780f) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39452865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xc3d802fe)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe05b924c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xee1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x13783e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcf597242)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d63346588b)) (.fork (leaf 0x102169) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394718a5)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc05792f0)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc31833) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a625449883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a433865) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x110a1f)) (.fork (leaf 0x17a2844e895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11b806)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e234466851)) (.fork (leaf 0x1021c437851) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11318f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd65a5348)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be3446784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e899) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1962ac45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc758730c)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d439835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe35bf24e)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c52c87d90fee18843e34267938e09bc42e8a5904ce1b9c4d8427590ae271c52a8271040229643ec821b0dce29843e389ab0c4a058c0798a65024a2b240808391126a21aa138ca5504222a7c0c1424d849a2982137c9ad0dce2962133c7d90436193c0798625024908ee52c87d90db608ea132c54314c1098636f89b4845b29643ec822c84bf233c09241838306295212cca570f1e2c2c3c340ef8c9a094c07780fb0416096212ec38914c1096e45188a514e10966094882510d1095e3278af10c99095649a838d14c1094e3858afb0e1109460798124849f102c558840c849b24b449a8a5f05c20e42125ca590dce1f2a08fc11f14bd090621b8ab5087108ee3af87ca8473271c36f89e110ae26b211bca5d046a2acc15d4235857e2972119c3bd14b9086e3ec86e7043508be2788a64845b298406a838d0c4224d4327422590aa088e40e886a843716444e3870a80f7101c207807b0886049a10cca5714621e1210ac1390d421b8c34c421386a20d34093421182fa2952107c7ab0415083650b8a1b0631082e45388a1025108262c788a710dd081e1ef84f884072424101420585fe0c04091411f823e238c101c90d025107ee46188c7024907de17e82fb024507d644e8a5c823f297c46f811f11c507ae17682e9024507a617882ef0245079e1de8a6083cb3bdc783416b82d6351a0ecc16b1a89074e0b58d4283a305ac6a041cf82d634fa0aac15518b107360aa8c568397055462a41c982aa314a0e3c15518a105660ac8c4a838b056462441c382b2311a0e0c159188906fe0ac8c4282b7056c61641bb82b630aa0dcc15b185106de0ad8c26836b056c61241b382da2f2a0d8c16d179106be0b68bc6835305b45e241a7817e2ea20b3c167173106960b38b9682d305a45c5416f82d22e220aecb7b02de05745b641a382de2da20d0ca4b0d65067e52785b4833b285c2fb877082ef0f14068417585ee048a0b9ca5d095205c612382b682d734ec0008d3c82cb05e452a416392aa255c092415f97422e8c047c5f9011e297a0adcc210272308a0accc3f1882047608e86bd14ad047608e8a5482af30bc54d8c3082ab31340a08c4e818318a452c40bd817a2fda005c00b180e2fdc062800b02c205b460380c117762f2c5ee800b18122f945f740c5979e2a4c5e840c197ee2ec45478bb2801705c4060816d179a05845df816b175e059c5cf80c502ae05640ad815f02aa002c7828f03165d002e0058b3c82ab05545a5415f82c62d520adc15f16c505660ad8b7282af055c5c140c582ca2e42060c16d02c202fc0b3816917c22f8c5e78bd117962eec5de8bb117562e645c580c102ba05645b58b6d16ce2d6c0628b5881832dec5ba80c082e32f945f9416f82de2d5c0958b5882df05645ad416d978204ec5e14161817e05ac5d640bf82da05bc0b0815d02b22df45bf8b7716d62db45b38b5b017e2d620b7c169171905b60b38b9a82d705ac0b48165171d05ae0b38b9c82d32e140018b8682cf2e4c0968b9482cb055c0b08b8082af056c0ab8b7082b7057c0ad8b6082bf058c0af8b5282c7058c0b28f031e022cb20b2c00b1675058e0aa8b4882c3055c0ae8b6e82af056c0ab8b5e82b7057c0ad8b5082bf057c0b08f011dfe2caa0b0c00b1671057e0aa8b4682bb055c0ac8b5c82af056c0ab8b4e82b7056c0ae8eff1dfa2ca20aec00b166d056e0aa8b4482b3055c5a6815902b63bec77c8b2482b7002c599415982aa2d020abc15702b23bf477d8b2682b3002c59a4157968605565268b3e80172924598400980122b6c005414d80122b64005414980122b5c005414780122b54005414380122b2c005400780122aac0054005800a2a040034141800a29fc003413b800a29f40034003800a29ec0034001800229e40014139800229dc001412d800229d4001412b800229cc0014129949e292c5364127949a292453541259496293c53441239492293453341219486002a08fc849000d045e4238006822b205c0014111902a000a080c811000503f6369800681f71b3c00340f98d9a001a07bc6c7000d03d6362800681e71a4400140f18d1e000a077c617000d0386309800681bf177400140cf8bb2000a066c5d5000d032e2e880068193173c00340c78b8e001a062c577000502fe2ba80028173001c2b98004816f001c2b880048163001c2b68004815f001c2b58004815b000c2b380008157000c2b280008153000c2b18000814f000c2b08000814b000c2af80008147000c2ae800081430f64004409f87aa002204ec25d0009026e12c800481330954002408384a60012040c24d000901fe125800480fb081c004407b824e001203cc11f000901de07d800080eb03e4000407381ea0002038c0f3000101be058800480db02bc002406b815a0012034c0ab0009019e054800480cb029c0024063814a0012030c0a30009017e050800480bb027c002405380fa0002025c0710009010e0378004808301b4002403580d60012019c069000900c60338004805f0194002402d80c20012015c05f000900a60168000804f00ac000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6c45f78c050016307a18cc30b18cd055e63d8c79063231a40ab431982ce30e40e281cd03770c2c632416783760c640d78c0502ce06c45f84319983606bc5ff8bf71832303454a8c0a835f059c5f28bec82d305745ea416782ba069c5ed415d835e0c6418f816702d20c5c0ae431f82be2e9a18cc305176d0c5e5ba803316ed001e69680071a5d0c566b380051ad10c4e6ba83131aea298413d8d768627297442d8d76862338dc1e58e34861f3a6c4e48e9c84eb09d4763850b1d8909d613a8a64861b3b9c0a68ee883673bbc0048ef08363069c5ef81b3060a05845dd41a783620c340af81a6861b0c145dc430b98b6296437f8c5c8613356c1248d58860f29540c5804904210c165d88097176505f66058c0d0d0a1a0409441798116021203cca5502f201e40be430394ca284c3a889fe86032094439421f800209a410f821685f726c458c89aa85e3187430f812485df0b743d6825a85cf237452f42dd8f5e1ecc10542d394ca27e458e89fe82eb0bcc0ba406f80ba01840ef406980de01a40ef42c993562c0c4d942c589e6299215fc24708610aee4a6894f02490ace3748a58852319cc094405990c6219409240338066016452a428188861114093423b9176230409440fb91be297a07bc921124a04a207ac9bf10ba26aa02dc10b049d00ee11f8443007310ec54f84348067016c2d98a5c806317b4327402994aa297416284ad052e0adc0bc808100f2049a013ca590dc21d9c3e240259462295a011c027004600cc012828114b21f6431086e70f8e0acc0c1402581ea00ec01c80350052008c09580f7004a299407d86df138e29643ec87f904361f1c3e580f10c4a0494530885d135a278411d40258062008c01280d5151a036a07bc0310046009407b80d9076e298211dca5d077a08da07dc54314c103d607a8a590fb203ec52b40f5804a008c01880f501b203dc52b82c9047509d67628ec70522286452f425994b21fc43af87c884af1f643e2425590ba25544d540fd8a360c6207dc6210fe21d7c3e440f5876e298201dc02500520b7401d8a6504ba0bd453040ef841621b2067c2bb14b900ee067802305ba00a401a803b046d00f664b8cac807700f40128023006203bc16e80d9005200ec12a803905a6095c001812b138e09d41388a5e819f271c16e80350052008c11b80330072009c0188025004600f4077812b005200ec16e82bf01b203f407a80cf01f61f6452c40fd807a009401482dd04aa00c401180ef01b20a0c52c40fb84aa03ec11280fd024903ee1388a5e81eb0b9c07a80fb04b20acc0c142e78fb2296215fc025004600c407782dd01b200a401d8035007a000c15f87d914b10afe11b825504ae0a3c5308271057e297c412812881bf037c078812485630f7c158428594520a120c1ca5503062a7c10842df84b621b216ec3b714c10b6e52b80f501f61e3216bc6e105ab1a8c34c41479d5e051c75842d38fb2296211ace0106a6380a077c029151a00d401180ef046a0094197825c859f04a441288e681df03bc01c8025007a03dc546803b000600a409589c704aa09d41388a5e85931ff43ff80d4856b0b942784275851e17cc2f68225104a09d409481250e661b643874275851e17cc2f68225104a049434d812884e329841c68ac3071103be0778a5884cf374c6f441439c82050c721425393c226d2116ced1056903be0128023005200f4018803b00722a3411680f7006a000c0958a610712025c1298a6107120e345618a5f04aa1f6432786250ff2271c0774253865e08d2077ca5704a603bc11281250d7603c43c740f7951a00e401d8035006600f40138029004604ac16480f714b2271c52a87d90dce086c13386e70fb2271c1388857135603cc52b87f50f961f1c06f8639024a0404147426794ba0aec25c89ad1362217407981250c4a037c3e240f7859e00e401d82c901ee29945468035006600f40138029004600940958a5514c209d45648a5d07220aec25c893504cd0b3e07b8a65151a00a40128a6105ea0e22164c0f714ca0b242a18a60859300a454680f714ca009416442cb94c20bd41c442c994c20bd41c442c78f1e295a154c3e509dd03de54680350052008c11b812b004a008c013803300622a3416382a901ee00cc0138031004a008c54682c705920acc2378210859329643ec86210f921d7c52b42a984e2271c42b82a914b103de0148a8d004600d416480390076271c0128023005200f40188a8d058e0954530885710da03dc15f820b05562962164c235004a00a4546832f04b90afe2f982bf14bd0b1e52a80d50402295c52c875f0fb2092a162ca5d095a0aea15fc2e1071105260a48eda856b052476c42998532297a159c7fb14b10ac628384f6855f13dc55384ec84a3045412842ab8fb20aaa156c88b110221b2155c6e701f31c3407c870a81fb1b8c34d870a81f703f407d870885531f6431087fb0dce26ac3e7876902c50a9e1d98a5c854b18742f242a3926a0a7e1c58a60853b14342794299863a2ac418f429794aa12b410842959cf6111c73e42938e2e1c7c38642919d8a1474763428f90d62c54434428d923229c20a4ced502923b5a07bca59004a00a401e824d050503d607a80f70e110a2e4e388570dce26b2144c7690ece049212fc8d104bd0a1e45289cd10d90a165178a7085071f64310864e8503)) (q (ReplayFast.packedGroup 6 0x106640f838c882f1f540cbc6e70f9d06460c8819704250f9e159825686a70f9c1a94415848a085a158c2b114c9104e532850903560d82208c221042d100e0c3818b04250ffe1fb83f502450ff60c3818b024d0fce37389c705f50c96373832487e309f413f812287d325444a98124876b254441f838c8763383c70882351bea375c6f043ad94b21b6c3ea836a875737746f843179b6a372a003c0071b3d0c4e6c48d9e839f073c189430f99d233fa186ccbd19a50c2e65e8cd8860b0c1465641b5836a3222184cc6f191107060da8c82834b31bc6414007861206940e080071aa10c261848d8a834b0c2c0d283b51a2d0c2e18583b11a010c2e18583ad19d50c2e18583ab19a90c2e1858317197d0c2e182830f195d0c160e3830b1931071e0da81c7190906d60df81b518e10a9646885eb025a1d6430382a485af04e44a9876705ad09d64f485be82df28fc3a4415d82ba2fec0b7830d182506fe0ae81bf060a2ff20a3c14704e90c5618a827487b739e474443d99cee3a221ebce571ccd074e71281d287ab37fc70a43d39bfa38521e8cdff1c250f3e6e98dea879b36ac6e043cb9b5a37021e3cdad1b850f0e0e58d9482d7342c0b543bf9a1a05aa1ddccdf19e90ee66708cf6839b32d4664400b801632920e2c00b194505760e2815d17ad07165e98bea83673b7c0d941bb9dbe3b8a062c0c51919068e0628c8a801703140058c8e82cf068c63940c5877206ec0e681c5018a059c61d43b9834631da1a4c1a318e906ce77081b282933b4c0a442759d8209d2195cebd0691051e74c8146862b3a5c0a341d99d2a0762188ce9303b1074e71981d283a338c40e841439c5e050c1888e3a8287050c72341cb9aae072a0e4cd550391070e6a981c28627353c0e04309800e0c4c18a8d4d0612357218ac3151ad50c4e1898d7882d734740b541b79a3606da0d4cd190351073e68a81a4800f0ed40e780071a260cac6914007800e34c21daccfd0763339c1d6ccd1075732ec18bccab061f3254185cc81038f06d463641bf982205ba0dac30d0616071c0df8c33181e06d2185c30b18bd0c365fc830597a62f9a0afcb6702bd07965b2815e836707940d9830d1dd906ce0d98ef483cb0794182830d1dd50c160d98ef2828f051c756830f1d45051e0a38eb683b30764755830f1d4107660a38eb483a7074c1888e3e83a7050c72541d183a20c4471e41d1828639220e5c1cb03a20c246b241d1862a35ca0e5c3131b0107260e481cb0612358a0e5c3151ae107261898d7e8387070c0e483091ac1072618a8d6e83870c4c6be41c18382070c1848d5e83870c546b641c1862635ea0b5c16b03820cac69541c1800e34e20dbc1d9036e0cac69441b7800e34da0d4c1d303520cac69341a9800e34d20d2c1d1034a0cac69241a5800e34ca0d1c1a30396031461b81c283470c2c631416f82de07240e081b7186905be1858c6082bf06a4182815f034a05bc0d183168753254c352875706e908ce4308857046609721d3ca6105f20edc15e414d829a290218cca6107360c62039c52b00e50e9617d89b1096a297215fca13057d0b5609c82d480b7111402d400980122912018c625006109be2a1826e868b05b4401434186862ad41a2412f868e2a341a0410b8282111408c8187021604ba1d1ca6509ea2b2427843a18f8e29621cfc4ed14c90e6627b8a64872b1e3452b43938f12295a1c8c78b14ad0e3e3c38a56871b000440c438b829a153a1c4c39314c10e1e1c88a60870b0e3c53043838f9229621bfc7c514b10df64728a5e842f000410b437b9136297207fc13901fd0c6e18d8a5e863b0c7452f4085825a021201bc12b006d05fe0bf8a5486f30504097417b82f629521bac1390d310ae615c8a5c86e7053452042c18582297215bc2b714b90dbe4ff8a6486db27e4532436b8f9629621b4ca0114c90d9e4fe8a6486cb27ec532436189de29921afc12d0bc90cde3e68a5883731f1c52c41af8f8629620b4c0090aa503160dc80c5182a2f946058c0d182e19e45fb8bfb17d205a45e780c117a1031619b81af17ee2f945f480c502d10d6e52c87c516021f22013ca590fb2009a1acc0b50166048a1abc7d70bee194a1aacc910e6e324a1a9c3e902450d3e0218126869726c458b89a8862f0c5c5bc41af835e2ffa13ac2751d950d2613a8ec8866f06bc600415f82be2e92182c30517690cd675284b51d4d0b366d782cd1b6105e609682ed02f10cc6671879919c90cbe700890f1c050cb62ca8870865734840b68d1e865336bc4548db0864f1e1452b4073848e10ea038c07300e20592192c9c105f50c061058301025106060c08a54864705b43f78a550966015c0b243218236295c3f78a54863f283c5048a7086330b841c742bf942e286c52f822b080d0af61c78ab907110abe115851b080d086611384430815080652b860b043106c6256813508fd069e37186eb024905b652c82010ff229520b0c2af14c9056e15e8a5c82b31bec37e812482af12cc15f41558256160206dc6f70dde049205fc857137e21ca05ec0d5151a036a05dc34f069629ba005c157063205540ac8167187a056c0d881a7001602fc0b0816d183a302c60f8bcf17ca02ec5e88c0d0c5e2e8a05dcba9177a02f45e78c0b176202ea05ecbcb17722f245ef8bef017a300a0d3c1a717b22f945f641b197ca) (ReplayFast.packedGroup 6 0x34443f38d0e818b072c062857b190d03160628c9e8af732446498c7f154a31f22bccdc70ad637122bbc62702a911c61f484708aeb1bcc0d741e994ca07a4224418d94ba015c1de82b6831306340c48a6e8ae717b41af457193662bfc4d4443382ae12cc1238acd086515be016804102f515b653083bd06f609c20cbc7f10c42065a130c9e104c10a36489828c8ad70be45304569940a29c20ccc81f0885064e0c981990425159e508846087730ee46668cda81c31944070864e88c329941b28b0b06d1070e060837e835306a40e141a38346327a0e5c0c5194107260e484610396365a2aac1c91b2512d60e48d90890312d452e89e7090112e60098554866b02b44aa8334883b0fe420e42e984e60ba425c456585ea2982271c4e314b113b609e84ec892721742494563890a272437382fa876b233c1da41038262040a122c3e1048a1042251c4a314ad002649e8008843f0f841798245043d0c2618a8308864f0c9c52b4561938e045a2afc82d137e21aa1b3ca1706cd157651883668ab71d541b2455980aa0ada0e8ce2103a1155e02a80368aab0ffc257443f892210fc2074553938e15462c8886a87db23141f6454f8d4a0dd22a6ca2506e50fb60b183ec8a2b1024207811313921c2a1f6ca170ea214521f5c3eb07da048a1ebc82d0885035e06b8a8501b1074e0e983d68a07382c0a1c5031c3a050a071c75d0eb60492035cc0d1816038a032c06500d5152e0dc8b0906fd15266d78abf1b61151e1e2805701b1151652c86db0fde0daa035c06b03bd14e652c87e90fa60e0a0d7ca59035e2bcc1b5453787222be41c945358e9e1824226427b84f6297442d41e38136049a033c1dd00ce078a299ca57199a0cc466b8cec89a31644268452f80da0d02296c50d09f1149619083228a4733cc6668cd6894f129c247812889ff13fc731412f848e04ba218c4ab086110e625584388a3b1d7c28aca3114050a5e52c842304ad012e05380a30a2a2962014ca550052297452a804d095a033c02582968a2f1f5c2fb864e8a2b1f54211837e8007000c1ae81268a27046c218418194aa05fc54281808053015c0144511938e26d21d6ca590fde0eb2287c0d500be0342285ca5d1b720ca2148c6710521027604e81268553299428382a88a0b121415744cf80d601940ed446394aa04640c3817e8787030419b4349925224cc5384335846212f41c641d3899e074a0a1c4cf02850c5619a8348839f11840e741c388c2070a0e4c461039106d623083c283470cd40d14167866a059a0afc15f066a06d2062c3350189001e0af833508c2001a0e0c15f066a07020e3c33502be071a0dfc33502be06fa0aec33502be05720e6c00b039907960f28314828f07940a341d983ca0762188c1e506210f5e23183d683a3133c0e8450388c6394a27fc4631ca913ee3128627024913de4998372846320bc1188a5e89eb1894313816289e7049c1408229081113c652f812509de207407d44ef9192232c09244ed8956046c0b240998132049a275c9a506fd13a667181f319c9138e3af824a89c309a4136812289bb29943af8a3106d910b621684db8ebe295a15ec2bd14c1136660686791815134e52c875f14b209643f88afd0f8513463f1870a860b057c19a81c7007a0c141aa8c7e89930524195822d09950c9e1c78b05064d128e3f8875d094512f642a88590249119e4e38466838b26fc4d9400b866a071425e8c7d08ea132400544bd8346002a23ac49d18d1118e72683f91c9d0cd661781131861079619a8a5d1d4e118c25e415f82be16540f2446188c2297c23a44cf9c5624d471444cb9dca06ca264c1670189112e2258a5e8477082c11d8236898f299429582b0896f12dc25589ac809f1c6c0cd804f0305131625b84ab13650d3611f834d025d130e12383b3068d113e2278a56898328c42988346808f008c0238036897f12ac23f44bd93c2295225dc591138e069c07c414d9386053225cc221095d045e436811710d512be121821685a30b440934009945a0022254cc910336324a120c119088a0902253cce30f463392252c35518fe0692251c605064d05765f2815c8943324439e8c92893f1f8c0ce449d9922063c64943639c020d8c701445194ba229c2284435886a2acc21c449b8f4e04a224bccb91981125628484f888bb229c22e449392aa120a247cce30f4e339207bce0101ee380a004c9dd001112364e389aa890720741c64481896e29521bdc27904e6048a0faca5d06f62c4c0fa44759a9208c46a544619a9220bc6a5444188821182239c82d017d11c61ba812488df091401c446d9bf2383a233c1a7135511462288a5c88c73a9425b8ea688c310fc537445f8f2a04a222bca61070a2aec14f445188a22c4c22b445d8b1e115222bca5d0b4627840fa4455938e114e4368b0d10dd114652e85a313c20dea227c7950c060e42226c5eb06bd03362c7886d019a1c32167ca570d721e4c1ca40c990d60324439411f94be047c10185f5059d112e1018129104a0df2224c50d06c106c624381b0888f297c4168a2701f5110e2c889d110d510de49685910bee1f8c327442d8a5614c41b64429835a06ac1f841558b0e0552213c7dd0705109637886ed0249108e37286e1024910861f183e102450fe64ac83f914c910764a5852b02c1040e081811b01fd106e37989e11351))) (q (q (ReplayFast.packedGroup 6 0x189c28b461f8c42181a173cb1b05cd0f3e6de83ce8c3b29941ef852b045d186e28881228b4b215c01b42cd94ba366c1668580836707ac2d2401184e600420a4c14903650b3e52b87ef0e960b3a075c0eb181916ae2d585768aab15546d342cf94ae1ae43c982ce858f2bbc163461981c204a230bc74b08be1dc207dc5ed01f50b3e1638aef059d14ce29981a88a2f24b42c38516853b0c04569829c8c2b2b4c1b0461382ba0692308cda70b9f36f42e745cb85d616961cd829e873f0bd41cf429d85d60a722d1ca2b120915ce4a7875b0d3e1adc2d245238e96148a1cfc52b073d12be6fd8e0e888f1d5427a85a287ff1d2c2ba437d95d20df21dfc7770ee10bfe312857285970f7c2e542a794c20ecc165401185fe12ba007c011001e0ffa0e4c2a714c1065e3ec819682d705ac0e441b5877e06d20ddc16b036905260a481ba879f111c1e7460f888e379a2e7c4471bc9068e0d185ce818b03142e745cd993a173228ac40f0a290af617a82bc8bdf17bc52c438981820e222fac5f514b115e62bc8a5e856b0ad453246078bea2962058c0b901610cd6055833489db0f7409a8487097d0f863038a58841f083c52f429f853e2982174c3e105d1124e2768a5485c72324249424585c609120d0c1130341067e019819e8c1b05642d489ac8c1714241b0403f84da00fa2f0c2f50bc1021e0598091010d116e0998131024500fe099803e88b3116c22c812687d714241f5836084eb09d4402454d925a270c2a6403d807a0c2a2a6c7e50a99181e31087f10be918160b6836a8c031fbc0d745ff94ca058c2ad45fd87f20f7c2ad45d194c20b841cd838689ef270c3f284f68a9330340748c0a85fb0f1417e440f881e2a6420440ed8a3e141c07d40eb981603ac07644838df605642d48482854f215c13d82a6857b03041db82bc8a1717442a4850a8b03368c2f441c58902252c1a581c50de6215c2c0437990be038a195ca650a560caa0f7c1ef06f117ee0b180db069517e65308359099106de68381b6854f0a9c16545f58e961f5c1c145f182b2038c3f881ae8bdf1fbc07181ae8b03160452a45eb993617322f2c4e10829159e532894b0acd0bf617e85e4856b143415a44b983ee12e409145e99b7217422f3c1ab035a048a13dc27b14c1179604a833c806f24b401b45e3835a0dea2f0c3b706b20af20f0c75f035d077e0ef8a9703c1177e01e8cc28bbb00f41864579942215e22edc5b714ae176652c85758fde15d22ebc00502f9175627f8ebb0ba90d1e5088a028353340c0d44087810e021204ec34700c602722eace731d0a0c440a340ed81da29ba2e5c4990b951446059809501a100de105803685bb1b9c288404585ba01122e9ca25143e29c218bc85f05110c4e18983168ab7299450b855a8a8b29643af8544820f2964373875506fd03fe08380fe8a23215c28845b98bda069a0cbc75f032d16be2c889c701f115ce3ae86090ae503de0ac80f683b307640a3420f8bee083a1aece0106ba380a07bc9bf10ae26d2001ce011c060d8c00180f68af320b407d444999c607cc672432b85ea0582180ca6505d6112201bc4530b1a0c02011c023006d001e0038316845b0cac11644c9899229821d8c51f1422101a0c8c19107610c162dc85af06090c5e2bc8316879f15e41e742678af2099a0afc5af02bd001e2d785b9000d07062d781c0838f16bc0e3415d8b5e057201ec5b9007907362dc81cc801716e40058cb5199505260c88148845b064411645d18af2373a2e7c5b9196517362dc8cb0888f15e46e842ef8a3e14241b242538de626fc4a5885704a5083e4968446808b0bbc107825a806f011401b4389877a097214fc29f15220e2222fc79308bd041608280fe807f00fc2cc45cb821e142420345c986b20972264c3b70595051e0c881470991171e1fc84be805700ac16145c593821b9c4d545c394ca284c2ad4041937e252c4d5402d805a01040c141e380da010c0f141dd821e07722e0c52b09b629920c9cd990a92366a0c8cecd0a623b3a05dc191032602ea2dfca6101820ef413841f383e607bc09345bd8df204dc52a45bb94be209417345b9994e32a42dbca590ec2295a154ca650a860bac15444d994ca13641cf440b881e2a7420545b582da06e2187c4ff1ce5073e18781ce8b6708ac20245b194c20e1c55e8384837f06fc2d7cbcf01822f422d6c4b51b4d0b9e52f892d0bee0b9a2d4c85d10be0492289c3e50a860bd424a44d9959e0b120dfc1bf02ba13645fb43ff87fe091c28945a58df60dd2102c13d027e081203dc127045201ea1a0c35101260d022d1ca590fae0d6a2d0c1a919da340a2cfc33d15820cfa1b4c36906d9072e109834d0686024c09341a9839606a20e7c1cb039d06de0e581b6877f072c1df416b839605aa003c1cb000d167628d810f080a2b342034369960e0da22cdc4210502093a2ccc0b500a200da031c34700c60cf22a7c52b0a620dba291c6210fae1f3a265c94f0a9d0f56086844508190ec66f08dfb07aa074c1ec81e50292132c116832b06223a1473984ff03a2383c1d8832f1bd9125e67885230662125a2cbc94f0649164e02b80bc83bb146c0ee458b99221d04649444b8e262b8438840b1816202dc2254589800a04a22c2c95305a9160e52e84b300ae0ada2c0c4b314b915fe28f850706dd15f63cb83928397) (ReplayFast.packedGroup 6 0x131a15bc03304f6091c1d984b3111e0ada338c5c10a9d14b6295852c894714c408e84a2843b0b8417a82f90ace297a0bac21d02e9090e52e82430b0519662d489aa8113022453242838b220a0a111c92d0445194606681288c9b141c103458794aa062c33744158b221c2a200c415080211ba2afc5870abd12f609284bd0a6d095e52c86e704ad192e587886c828f39cc1ed81468c931fbc52b42078a56081a1fdc5e707f60582014c02914b9191e52c86e70fe207c63a581f08c83295c35d87ef08be0b1a044c94b0111174653083b70ba118f631e8a5884ff046409341b194ca23240d8409184fe008a044ca1306c9021604480910109041613f827d020a0fc202dc05b05e1041608d8104875f03045308271076d0e5e1d783970b61041609183530209185652e83c5048e160a146c603051a24121a3ca31068d0b16532861505890d1e462894b068d18fe1ef82f1824e0a04178460b82c612322d3c95502c6169c051432b94ca0fbc2a1832a8be7192c43945e181820edc2d845cb876e0e1a023c04702450d6e53284ef0ab50a4609a84be82e70a440b942b386b60dfc1c18a5502da015c0b282b28b87182c532415590b20552247c48f14ad0efe31085f3125a19c42c887d90cb1068e1cd865082cf068c64880c502ce31a45518c9286fb1d341df426190ae09820ebc37d14bd05d60ba81d68b6718ac3244425884a29622d5c64d14b115de3208a5887d70fac532454b8bc229820d3c0ad034d028e0518576829b24cc0a6408387ee020a29bc6f10b550a7614e8a64873f0e7c53245238b962982223c44714b1147e3f8852287ff0ffc52c436594ca0dbc58f8364872b14dc52b42c794ae0b1c1ca44f782da191a1b9c9d706e5132e2a58a5887eb283c27b401187ea004217fc8c705fd005e00d801706a90b0652c87550fae132a15fc51f142e0afc52f8acd0b6500be160802f056d0abe08782ae868b252c2e142af89320aba180c63f14c90a4e53285e70601036e52c87d90b22271c06d8767051213ec2bb8293074107667408eb903b10aae045831a84eb271c2c882aa833f0d1413a819e834f069c4e384d08cbf1d0438646518faa24d4268859109f6197c43642f18452103a148c27714b9045e09285a905e2161c08b82910ca119be02682108aeb29642ba8159035e05b4183466d8ebe19020f0c1e114b1134635084d08cd70ef402b850e871714f41c5464b95be21ba0c7c6a3023a192c0c781808337062c0cd457790be05642bb430386de0c0c28f807a8cd30884204461f8c3e296231cca61077a18e2333c62f0ccb2a840bd438781820e1a331c66314c901b652e84b300ae01b42c145c592961712331c55d164613720d9c1b314c105ce52e83b302e51236373848c89b705b452c84db035d0b264df82c88cc3150c53045af8b5e049a130c163138e098221cc127050210e20a1ce0d0285197e070820a8cb7295409a84ab069a0c1c1a1ca5507fa049c08c8180813b061c0c583fd047e0272036cab70571017e036805f068503fe18a8a5518fe321c07f46579982295c66e84968cab1cdc0ca8a548ca7030412e409594ba091c1d98583012a0dea300c3b300c7091c031409d813a00e22c2c5850c8110962128600828f3a1418881468c9b05642a5464b8b22274438a436194ca14241ef83608c93048c1f885988c7724b401844a98be60fa21aacc9119260d5452a84a90c75191e04b866101a118fe3af836c8883044c10d41fd89b618120cdc19b0e1905363ef8a0b029903961408441009207f407280d48c6f298413b85be81e303c413b8a608c330b4411e82b88b5f0a0411e843a87d324b42c8864c87cb0ecc026805502ea0272078c0f114c104360868445081106c65328a1103610e260b182dc81e31b9c07887d90a96295a078c3dd01e10b662c8870c81e318840784205925a164416c881d04090b6631287d9084613ec079870a840b044443540f181e2299452b875f077a015c06084ad0dce1f6427a86310c0a0b4c02f8531086a00ec123812700860b0a0d8c3e906c903c653087d90c7e0f9425685430dce06c407885430dce1f6410283890a96295a078c47f139212142c8892d0b5e086c01880f10c6e16a440e8825019a13ec30c42d185b20b4230bc6a90c2d18fe53085430dce1f6417a863f14c1181602b860501a902060678081056d0b7e42b82de8c5f05b431741e98bce07a2322c1ff02d10dce3ed8372823f285c08f43d7925a0f5a321c92d0b220a3a320c7d90c7918fe1c4837e8abb29943af855c8c7b13ec1bf463b832a049a1b9c92b06e518e61ac838686cf29943aa836686e728341b94637925a18a2318c60501a10df608f820306f918ae09f862a8c5f0474390816483e31f541b541ed83e207b409341038356040a07fc0ff08ea17aa316c7e906d510e608c8438830b04640c245c98b9229821c7c38f07262c2452b44a5832a04640bd40ff861217ac25285cc810704f40d5811b01fd003e295800e80ff01fc04182b8886b046422284348b930ef42e4462b827a048a314c591138e16a443545e580ae0ef40c688a9058514764a5851c89970dfc57a836a877f289c35283bf099503ae6068c0b01d203aa0ebc5e5024506f60eb81bd045d11660ae83e117ed03ae035845901d5184625a86108c4726fc42b89b28b1b163433986508a2f)) (q (ReplayFast.packedGroup 6 0xb843eb81a70b221b9c4e3870d099212dc100800509461a1431e4005818e1c940b68033009e18bc03c8213024e295c002823f08be13041c74201876e080427b443988722972264c3b70402143a1ccc7d7142614d428e88cf0b550d5e29583df07310ab649682ad15ea19741ab44398c2a003c1bd43a794c205b41db85110c4e18943e082bb14ae0e9410e849307e2194a156ca61076e24b42fb816d0fae00cc2c886e7138e10dc06083a7017a143c068854d14ae1fa43f984bf14ca1a4c295885707420f7c1f482ad135a03a421c44bf942e13d40c883a514520b7c0b943a78182189c31282bd074e17fa122c493048a0d62251c2450c55122e5308543099110ce07483e8844b089426884fa886327644dd89ac885b03e4070409d830614ac1ef809c80db297412383c500d9104e09b818288171fcc3f485d285ef215417b43d5890a272437389aa83c70a040f1419185a61a4450141479cd612d40c88df9046a051a1dacdf9028f0f4470781d303a2051a03dc3d500f5047e08f8a5e87430f7c01d439580d60d521c8c6fb13550cfe34d8cb90cad0cce2e3865084bb2984532825d0826178c2e142e394ca179c14e40ef94b2295c0ff80ee815703bc52e80a7015627841c48a5881df142452a8a5d05c6297c52a8a5d01de215433082f50666198421485e8866713b4199833f126a0a7a171c6610bd2207429583ef0cc200044968529035a18ac25f82e307e2092408d8430867f19844e3859114b21b9c07c83af01c10a6614c89350aa10cce3ec8a5881df295c3308a590dce1f64077848504d60fbc33080010fde295425f813d0a9503be15e83a081c3038407742f7903e0ed2179c92d0af10ae61c88395073a0e4a00ec48b0039018e29580628497297413b86148327299446784dc82b7064c6d140fb82b62aec15c403594be232c07d402b806a00aa054c0a901561da42bb424394ba0054009837b0485080606082570ebe295a0f1c3dd081505de446888310e5055e13d848c81bb296406e82f505f205dc1fc81e30b82055a0f1c2f514ca13d412b417794ca10b421940dd85ea299452b875f01ba05b43ec824a81bb295c17a8a65032e0f1402b82f905ea2994123811905ee14dc179811b06b212cc1bd82c302ee295c3af811d0a1e024c3f880dd0402078c19f842d0946169a0bbc59302ee010c1998281048e00e41fc83dd07e506fe0df85eb0b9a15ec0d241919bae297c735819082cb059452a41a98b1e197a014c3bd14ba29543358028807b00f430981a88c9b17ac23a815c8c83073c186c5dd08ea0c320cac19502f50bf6295824705f90ad6532852b0569186e0fb827c82ef015c0bb4613999a1772173c40d155e10220aec15d0bd617342bd8612841f297c4168a2705ce083a0f7c6a70c3e2fda0e6c1cd03dd057e353815e8c1f36fc30744b59b7a183a1e3c4b5078d06a667781a882cf059c66340c5818a3312185c0c5198d002e062800a860b0c14185430d860a0c32184c305198506fe0df8308862b06fc18a415d82ba0c2223fc61b14a90e961d2847e82eb004c0ba4105826a041229bca9f14ba05c408d837a83e307c452c43fb87f629921e4c7530c81012e0258a5883ff1bcc0ff4169879205a2294c4850d15125e172864c836302ac0d84345868a299222cc52914b10da61b48a648033006452a4091816a0242051c0a70145069e05481a682d7216429b404b8c4e012a07fccf918fe059c52b8ccd0d2a11640b580ff092d14d6468853483df0ee40f7441b90ae106a0f7c1ef02d5125e24b81b68d4f057418a46a585760c9234fc94b06491a761f782908d37295c66683310ce91a6612f84dc892f331c66d84968d2f296430fc7f10c3d1a566668a5700160eec1dc83311972331230dc3b7060e012409881330c35017e049805f01a51a4e52e800f01291a4652c869113ea27dc53088cb119215ac1f9866107de0edc14b86530a561a52348c693014a295c4fb88cb11921a443308a59084a182c52a827b0c291a5621484948d2727dc46588c914b2108c2bb46918ad6232446589f514ba29841d989f70d2209dc32982968d23297453083b308ce09ec2d48653004d199e07082750ac204a2294c7d5020d14562c88514873b29540b6811d0ccd07fe3f781e082d307fc294853f02d10e16530853b073a0e12347c06500de035a346c93507091a2e4e48591051d0af615e8a608d1303041d045e985ea081a285ca590c42134a070c59101c10b36166850b0bd11a1e049805f01ad062652a8189026a0602342c95505f51a0e33083ef09f1146652c85bf0fae0dfa23fc2fb135609ec0b8438b94ca2344331427d94ca142430e40fd94be022c07e41f98a3207e41ce838a803b09ac2a1847e803304d4010801d003212ac1a1424584fa0912340c7a314ad14b6172852c8ccb299446283668b8f24b42b041658cca0592113c227024d051e27f814682e329741d9817088af04d42e384868797252c17d424394ba0ef412141ef8cae06da0c3c93508ad040e1fb81028213061c08481ee878f0f1c1e581931b4d19fe6788ccd19b506960df81a48cf716dc2ec46798b6e0e0a325c53b0a7e29ba196c64b065919de64385ea803f33e40db401b803e008400d85070c7d15862c88560801f12cc007467599b633c216cc9c705b119ce52e8d9906521602263ca6505ca) (ReplayFast.packedGroup 6 0xdaa179c4b308c506161fe8185024d0bbe350844a8587276418f422d88ea19da0a4c22d0291057e15f8df503a60b0c177415d82ba11d40af42ef87b207442ea42e3859a175216acd9914ba0f3419442cd89fe0f6a161cdfb1c210afe6fc83d28017002c1dd42b780160ee20f2cebb03c908b675d822c811f023c1af41e983d229920bac69914c9005600a8174847f1d2c11f40af8faa02ba027c53f009d0ab61ab8a6485230bcc52f40a981522962130ca13057d07fe0ff8a58848b091418241f9891207e20d8c0a7036109160df8308842b1bf431e416784da059a03ec4b300f907be24383f10521057e0af85ea83470704320419d8dfa097a039cd8300e506665328a310cc9058e16a839d06d5039652b8a2b0af900263f98008815701ac2a4863e806f0efc01b409f9b0629746cc83290c2101ce6c68672805305b43f9825b0051011649a839b0332215200bc01714c201cc3aa804b013e0304022826b0ba2122c52f86250eaa13d42ff821514ad01162c8809f0c4a01cc3aa804b002e298412587d7138e0e241fa885713ba01144e3801714c2092c2c88857026e027c31280730eaa012c1c489dd13b21b9c26d826107ea13d41db87d705c20d042f08a57126a08fc4368285063e220c2a7836f0156196c25d81a2808b297c2fb8a17125a114c27880450d42067204fc45900e501260248245055901ce530832b002f295c0b18a650a56005c00787d50e96187c53082fd05ea1804261837b048e015c1e284b30586027c53086e709660f1453282f502d201cc02f81c301c9060e250858b030505864a680f482b712d40ad860e828f12cc1e2807100e502f6239837b0bc9017e532853b0a020d5a00bc6e702c629942958a570e960cc46668d9914ba3aec7468ded19f207bc00583bb02c2360c1948857138e06ec1e68a61017a005c52e8a570e96017a00bce5b07be0a5432383ad096e2fdc63f8241190e072c32680170a92007c5f285ad03820f3c70b80b9028d02f652b864702c629941ef852b0742297c53082f5138e297442b86e70faa295c3a583b703e2070c25b816d0d0e09040938049017a17dc219416182c6299453082f5056e0f7c37387d50a56295c3a5861f076e05840de827f0a1214fc29d81f103860144173816d0d0e0aee03880bc856f295c52e874b00bd059e0b382e284ff299417a821f0bce09f20d9cd9914ba15540d9416384fe015c53086e70eaa012c0548163074a271a159c0a30c15011e1bd804680e70f7c039427f8eaa1b9c13f895712aa15da156c049005a02f213fca5d07e5094617a82f908c1093e6c78da30599001e1948006847f1f4431641cb85c20edc0e541479b1a16040a3421589de0b4c35082150ef6127a112cce50d02338a100c16d09c506ce2e78328830716241aa40b98bbe33e4299401f861619fc00f401d89560fbc09a801c815f02bc05c8616800b00143a58a5682e7189c31282ba80a70ef41bd80b300a5059e00a801309c206ca0a5c231045617ca09bc929114621b2029c05301a1047e52f88c5023d039e021827e8053297413b8028818f03041bf409d8eee0dd2044c1630d3101f621a85ae80bf0c942cb8257129a13ea02cc07d0c95013e29383c10c8900e627b844c806712840be4005800a1fc452b4005800a060c4df8a61076e00cc01c808902da0d1417c8a651296284c1b7853100be1c943eb814b009e297c1a6865b07fa104c17d404f8fae17dc46488cb02b2295c1be863c80731b9c0278a610a8600143eb803306fe189c31282bb14c20e944df4005800a1fc452b400594c200cc0b683b70a22013c70b8725000a299475d85430a7614fc21c852b07be3a34194805902da1b9c1ef852b076e144421c853f0a76150c17a87d703860dfc05e850f01a201c401c846f0672031c22d809c818f1894313892d0bee0f7c10d81a7018e0fcc089825109f60b9c08080ec818f18944e386e70b2224b40d38205044a16a40b9848c80b3297c6ec85070dce08d467c82951cd631fc5fb86a7190e19340b383b71cb61f5c0e180bd0a1e034434d80ff00e206dc01c8515048e0ce41158d991bda360c1e685ad04ce173c1da40058fae29840a58857076e013c392816d0066164437389c70992080425b8a570fd21fcc02c8005138e1b9c2c883f5125a12fc21b400594be0b8406381a70e1a001423d82550aed01c614080e701c90166019872500e22984027805908b101c652f8a6107360b840b683b70a221f5c37381c3017a215c28785d10b6209b4270832100e213d422c40718ac626a424080710ade166a02cc6e7142e1f5c313862509ea06442b187790efe067410a81130aee13bc02c835b0bfa0bbc2a184070ae2224c19a404f809e1fc452b404f855a297c2638a610fae052c0278725055a00cc42b894b030626fc530816d074e13140b2811914ae08fc09b8135074908fe509894b0ce2060c53083b714be0b840b683070732072a0c1c6af0435013e1568a5f098e29843eb804f0295055e13b815682972974019816d076e14440b98537056e12cc15984f50919041e329837e809f013c3928a61006605b41568a5f018f215c1db82e10fae1b9c4e384c9096e295c0a58135018e041a0a5c183060e053c0a5840307fa0a0411f8229049e130420283f90afd031e27a83f2809f215c530803302da0edc28882ad14be)))) (q (q (q (ReplayFast.packedGroup 6 0xabc02b802d14ca0f7c02e8a6114ae1fc417f85090966019c09582790266160c2cc82490b2a01a402180590b6e06bc37d815903f6088c4ca848280cf0abc0168a6500ba298412181030bce0d5202cc10f14ca0f7c28483a300ce107c03f400d855e00b4532805d02062984121800d0266179c1aa400d80b20abc0168a5d14ca0174530810304860d64023800d035a0d5202cc02d055e297453283df00ba2984081824306b212cc1de8057021e142402c8a590dcd016604682810086046402c408d877a19ac347816d0b6e06ba021c2810086049a03fc151081901a652b82ff09660464222810908c60c8c4e3822300cb295c09280e30d760b1a02ec021125a16444e3822314ae017452c86e704361f64310829905061fc419b885f01bd017652c8a5d055e00843ec8a6114ae16444e386e70e1a088c2598057077a034c31380c1040a038c2f7815705f2181411b80810cd601741a7402d805a0192031c3b3048e12cc1ef810303ee0c141f2806309860264207406594ae142a016c2af14ba0084530802d0966015c1218069031601941ac8247012a0b342a34069855e0084016806914b2295c3af80c104ad01a652e8a5914c20ef402b84b30dce136c034805a80cb04c4046406182060bf4091404380fe103a016ca59125a16443ec863b04ea271c111802d0c42009c08b402d94b21f642c88a5d01e2271c373870d01b62984259805709b6090c1de80a101aa017402d819b005a026c021405d8232019202dc50f00c2049c1a9804d8b221152010ca5d004229941578a6114be0ba41ef805a8043296452f8a5d14c20ba41578021009a12cc2c887d9138e1b9c0cd805d0136010c0cb8a5680871b9c4e387d914ba01341de835903fa010c11b827702ae095452b89570cd9026e09c811b027a04c412a80db09f616d40bd405d8dce12cc02684db00ba0842046c11b00ba05fa010ca5f14ba0abc0108a6507be2984174805b94ca0ad402a85e680b3091c295843c8043008452c862114ae09643ec405594ba12cc02a827902e1008602c8a6514b2008426d86e68043297453083bd14b2016453282af00ae297c28d84b300b60284287808d004201a4093408d94ba015c1de850f0966086c06d86e70fb2044c16c808d07f2055c0408583024e10ac0ca4069823201a2010ca5f0a3629742598021047a08a417880fb0672026c17682aa8143090c52e8057096603041ac81390236028406d86e70fb2271c069825702f60b6412a86890152183414481a90e7e04840cf80a28143046c034c05d02c9016e52e83bd0486015c28d83dd04ee016c1ac805d0925016e287805b04e101760ff8a5680b7119403d405994b2017452f83df055e2974034810314c2090c1de82eb06b2097402c816d00b616dc0d786e680b7297c02e83df05690166081824306b229741de801b07be015c28d84b30cd6016402d8185019e051422d80530116077202cc3bd00360f7c02b851b0cd60354178805b0142042c24881ed00b101a652c805d14be0f7c28d82af14ba086c37387d9138e164453080b502261c3452b80d30c4e0304034808d05f216dc15a408d80ae12cc33584a509e501a64e385ef0e3a2174137406194ba143c18b405d855e297c1498a5907be146c52e8061021e017427384d709ca01f40468069063a29841b883770d1d017652e84b300ae006c08183df0a3601740608a610ada0bac0d68a57010e07fc1a1405d94ba12cc02b801b0206043c1ef851b078a2984121835914ae1d7c0ff805d068501861ef82af14ba015c28d821b0dce298408984db077a041c27384d700c201f2083ca6105d6041c18d8a5680bb0174335434385e20ff41a181190b7a136c0bd431b89ea034a18bc619024d0a4e52f82af0106198412240b594c20f7c52e8243077a0bac14980b504b9091652e8a6104860bac13b85c8838f32e463481bf198209140e385a109d232e401e85a1091e060a14cc7d90c42163433341078fb2271c0ab86e7091a095418b81068447217411141db94be076c046835105c208c414c41db94be146c046835105c20c6a06cc3151972031432b8675068a0572069c7d90dce132a037ca65016602d42f383ea80cb19540bd405d82da109c267805d01b10186037806501a50176030805d03b50d4e13d8080855f29541b18a650bb60f7c284852b0746298207eca5f04560e6c15780fd06a50d8e52a81ff14ad0ade06282b681b7296406d435d8ebe1fbc0d743558c362992150c3bd06b209c2113c29b0542101a06dc6df01521f644e382d904aa036c12b81af0c4e1c642fd414394c2089c53282f514aa176c13e40079bda37846fa850302860d8c1ae83ab06aa001a1b4c6331819089e52a81ff14ad078e242806b0a92089c0f1435f905a2744321435b938e190a0b3ca6114ca059c29141d99d0a07621abc75f0cc6233c1c58424800f366452e800686330edc18c40fd94be0bb407e434d807a16840e083458a921122166c04301f5076616681d88643271c53289ab06d21b8c190433987c612cc210837b0ab10cd60d3825e827704ec279432191a2233c2d48466863f0bec4e343058232111421e415f852a396c735815f1bda0cbc109c3d1095e0c1205dc0bb0cde084a116c22d037d0c362ee839506190c2642b845c860f12d4194430583a60744171ce5b1cd60a5417142f982da) (ReplayFast.packedGroup 6 0xe442de86fd04be011c40f841900aa17ca023c15909f604b4304808f06f6011c15c81df010207ca033ca590de60b242ec80f506f101264df88570c460bec44185bd0be608c440f801102b204b41bd81230c72166449a804880cb05640d7816d0a1e059407380d480c329643ec86e702c615da02fc6fd0b7a26fc41682ff03f617cc24180558492015202ec03f159209f202ac4b300ae063417980fb06f6021c1684043846a12ba020c23507a100fe0018a6114b2295c01f804114ba0bd420e8a5f105a24b405f88a3114a26fc147827d006b297c0a680350ebe284431a81910a720a12020ca5914ae000c0068a61007e010417a83608083297c3af894b14220644298834705ea0ecc123833d125a20b417e81ff14aa040c259869306f6010a01fc03f14ba000c530829d1296296402e8324807f017452c8a61053a000c4a582eb137e003402f8a55020600fc42b83cb0c46220c2f98231103e00440ac812d06f6172201fc00314b2298402e800d053a017c52a8103038a252c175850d137e090c1ac823300820e4402a86fd04860d64119818700ae295c14e875f129626fc518825f00c20dec096808b02f205640ef8097103e0e3415c80c9107600fa030c2430b91015602a806080bf07fc52b405d87de14b2024c5950659010e2f280be807f1a0424d403594be1a441484033925a25344a781250b52157a006c003001a2964373821b14c21a8c2a1803301a6295a019c16109f5003601980c10006003452f81c907ad0036006850d05ca0b12019c00d000629643ec803314c20a7452f40338b222744111892d0c9e16e4496882d13a2164432784150bda1a8c314401d8d4618f2006ca570006003452c85c50dce086c3af885d0d4615da006c50914c219842f4400794be0f5c416892d142200d42d44003800629940038a590fb206b40d585b70046298427082f50dce0dfc2e583df0a120a6c11382cb0881001e0018a650a120f7c29583a314c1000e0018a590c42134c52b4003801a29640018a5700b1000e1578a610046000c01f8499021e296400680fd07ba12ac10c801d10ae001c52b88c50ebe137451884f50fb213ac169400794ae087c3af8241000e030457984f505a628a40ff83b7095624b409a859106e6271c10084e308fe00a4093887500c608c41d88250800f295c3af825680072964006800307e613d437387d90996295a001cbe5062a32e40628c69037e195c157802314c20f7467c81b7039a296402180f105aa3664135848509561b9c14a8e170fb22fdc72d8a570ebe1514265836b18fe03040d285d1091600cc6eb81b304ce39ac12081e30006295c4628020800737b415f81d3043609d427a811300060b4c10c846d0ef207446668ce5061e0c340ec81cf1cde093c0038e5e80870f7452f85050226086a01ec76911a20db2019cbe50065008e0118a5714b21fc452c87d90c421b9c0dc403b94ae1fbc0b580648047012452c8a65001a142401e83df0aca333465c82af17ca0c54295822f0bb631fc1168cc119ae0adc6c18cf90376008c0db83c7035a16dc52b80670206127408788571d1a2fdc19485910fb21b9c4e38a611c2e070c021805d00be00ec6cc834d0b5a01cc1e7830700d20d6c18485c702be08c42538de3081210fc18980eb034501a672d8a5f1bb208d46f0821280cf0124006803d14b20abc5308a570dce1f6416c821b0226271c2c8827514ca0f7c28488570a5608e41f98431096e034c1d180f3048208142db84fb0342297c0ed836b02021ad427987e9041205bc0cd874280c7024c29780d680bb12c40b4405986360fca024c03d14b200341f984f501a6295a01ec03d0656298201ec2af007a295c52c800d14c2012402c875f10ae24b42c887d906e6013406984e3050e228c27a87e9050a0b4a02cc3dd0a12020c33082f5040e06b40f74049807a24b452c800d0b221f641b9885704ea0d6c37389c7050e0ccc09b80e1103a0814254867d0c4e26d414489dd14e2281c52b8285032100ce0e3806b006500f61578a5f007a2994024805914c101261578a5914be003401e83dd14ca0b94041851b0b221f6453082a90a8606b421482b10dce271c07c870b022601240f4806f0c56024415188570aa6158406682310252043409d40598552150c21484ec8093104420f8668807b297c024800d14b2298452b875f10ae121c2ce823114be0b841db87d90aa61b9c49a80c70b6100ce65c8be518d206fc660803d00b200ca024ca6114b2297c28d83dd001a0abc42b821b0dce044c02e8049027e11ac23e813d08f607ac20382a300c5012652b8a5914be2984373821b0226017426d800d10ae146c1ee875f0bb2034c024847908ca101c11883b7049a154a024ca5f138e003442b851b07ba0abc1d7804903b611a403d40638462154a02ec7d90182132c52b4059816e060a019ccb917ca31a40df8cc1038e00cc01e4043876e0dec2598247049a1794436402f8ece1bec1bf40298fd200a2016c5910859008e5fb8be5062a32e406286570cea03640ae82250bad003600682af00d9008652c80d309ea1372006c2af14ba12cc0168a650a120f7c02e8103001a091c2958a61076601541d181ad06f605c40178062801b0abc0168a6500ba040c52e8a6104860d64006802104f204cc011402194ca179c1aa400d94b2003452e802103ce)) (q (ReplayFast.packedGroup 6 0x31c27d8029082e234401c40298eaa069c20b85a9000a0aca012c00d14ca00940ff8a56804b00740068a650006252c52c802514ba0fca012ca550006015c530801d137e0034532894b14b21b9c1d240238d46086a010c94b01ed00760068a59003a008c0108a650eaa176452b4021804a297452a802114b2012c006801d0046005c52b819914be29943108625018204d4243875514c20fd427a885703260d940ac8a0903c200a400281f51326052c2ce404b801a299452c8a55003a008c00b87550fae295c017c02f0995008652a801d0046296400b800d14ca1d5452b804b0041009600e802314b2003452b802514ca1d542ec402594c2295c0068a59003a008c0128a5f00b60194033405b801a296400e80230fae009452a8a6104ee0ef452f8a57007e164453280171462015c25687550096016c2a0853d004e030431283dd00c205b426d844f0dc2108c4e381750202044443782db0475019631280c104ee29540328a65026a121c00b8a31007e015c256875509ea11dc0c9857502b2136c03c866b0605019e52a8a650fae005c3aa84cb005f299451884eb005d0196532801714621d543eb86370a32115c017406180ae0ef433580d101aa01c4123833b0875008653283350041009e53287550096164452a80170a6a17d41f38027052e05d412f8001020204442ae89c70a4a283c504886f06b200a202dc6e70a3100fe31087d714ca1d543f88382804b299452a8017118a00941b3402f94ca0c04017819c803b296400e86db001a29941ae8a56803b298452a824b001a299452c801d06be297c52b8a61007e0edc1708341009f0d7c52f89d10fb216440a6894b10ae0b7410084e313ba04dc4ec865b0fd229c45028670807f29641af8a5f14c200345328a570ebe00d61708257003201142f0403194aa1f64532838b0036108c27d818f05ad00760068a59003a297401a8a56803b29640068a57003a2954256805714ca1d7c4a58193006100d65328a310ebe27443ec8591029a252c42b82dd0012138c1b7813713b21fa42b440319296018200eca650ebe252c0c98018803729943af838b052d00663ec86e7003a086a007c5910fae24b428b803100690036530800d001e297411c852b0a25003600c8a5904ea00fc0068a5914aa013c00c800f14ba006c00b80ef0846198424b805a80bb108c0aa812480b71f5c52f805d0bee24b428b8a1707d213c406582ee809f005c312853514ad006e3aa83f3034e1b9c4aa8576803329640078a5d0aca0064006803f0a56006c33083ef0929006e223841a803300fc0068a5900ca003c52b8a55002e017c52f82eb00b6295425581350cc229743aa8019009e019c00d80ef09da041409680b3010a15d4093406794aa005c3eb8a1305ee147446885ab02b2030427d8397075204740fc818880cb003c52e803f14b2295c02c405f8a2e0bfc1f6405d94be24b408f405b89fa1484341403f94c200fc564827c80ab253c1c8404994be17dc49680b114ae0b3c1e482ff03ae207425e403f8aca14ac26c40358b22069c4e382230249003e007800d006a296428b8a57007e0bfc1f6403f94ae005c0ff8a54806b003c00684370182003452b8a61007e0ffc1f0800f006a296417f85170fae2b2429d853f125a17dc52a8a61077a295c3a580490df605640fd881d01da1872024c2f90c0a19ac0a3404794ae0ffc52a84b307c2015c52c874b0fae153449685f70b221b9c1f489c703e20be411f860501d21fcc1ce84f702ca039408c82df00b500fe53083df073d00d6006803507fe295a01ac00d14aa005c52c400f801e2962019c56102f900ae0d389c70cb1003e006800f14aa0ffc52b400f801a003c37387550fae031c5308a5f05820ef402b82f90a1e181417583850966013c0a3400f94c2297c175827c801b298452b802b001a297452f8003125a11cc45288a3137e20b4147803f15922964007803504f9003e4a5827c801b29645308a57007e150c56480470056297c4968003105a26fc006800f00ba019c52a82fd0c2a040c1bd400f876624b4019812d0eba14ac12385d9067a2954349800f096602f2023ca590056297c001803f001a29840238ac90a86015401f800314c2150c015804700be00ac01f8a6100060034023854300d226fc52f882d125a017456481030091017e52a806714ad015602a8a5500ce295a02ac10300aa019c52b405594c226fc416892d00ba090c1ac84b300aa0ef402b8a5705fe017c13d885d046e0204071806480bf295c4df882d125a017453089ab0722017a034c06714ad01760bb8622809326fc52c805514c2295c17f85f1015a217402f80f4808f297c01982ff14ad00ae5308003009200fc2a18a5900ba00fc2a18003009201a401f85430a7614fc00180470092003452b806700d6015c1db82e5137e215c31182fb001e120444185bd0a56091c09782fd0be60bcc0e5859f06f608c405d802b0972030c2ab406b808e00341db81030a56091c04a859e80d329540338a5680bb297419240558dfa217c4d5404987f2252c15a404794c2000c01f854314b2011c52e832500060fe44a582b4808f1434001804707f2252c29583a2808f00fc2a1800314ae019c52a8003007e150c52b806714b22b24286800d02060174024804704f61852023c24306b2015c1de8a5714621d7c25989bf1356) (ReplayFast.packedGroup 6 0x2452c8007005219ec52a801d000a09d424e8141000229741948d9901fe0f346c18be5062a0cc463f822d003e16b41e78e170d2e2fdc26684e710ae3a343eb85b70022003452b8a59003a00142db85730041004672d80ab038202e46c6807302b601040e982e303a2164437389c70862010c09b836b1bc237642fb840b015d00160008a5d000e29640068a570cf62954009801d0b6e00ac3f487f3000a009c017800d14ae001c33d8a5517ca0c5463f822d0d2e2fdc0008a5d10ae16dc24e80110172095c0118369038100460168e5b14b2295c01587f30fd2000452e83291b32001c014800d001219ec07f83cd1b062f9418a833114aa31fc116801f0b5a0f3c009801d1c2e139c7468d8d00e6056c02081d305c607444e3828b008637846ec80110b4a190c2a683090406235443c887d04b6180c2d1402f90ae069c37389c705160fcc2bb883f022a04042f98553041621f4499834914560a32016c00d14b2000452e801d10ae16dc4df8055004100ae0038a59001a1f5c2db836b0dcd00a6263800114ba295c00e8a5900b1009e52e8857114a27640fa401d94ae0024013801d03fe131a013c54314c10076263801314b200045308009000e295c077801d09f6069c006800914aa139c530842909d900763eb85350b55002652b800903fe2992004c00114ba001c52b8a550026296400685b7001229945188857138e1b9c190825509ea255c29a8417000a0172004c00114ba001c52b801314b200342db80270c4e18942c88a65138e215c27a80090dce0e2409b823f0039009e0038a57002629643eb800d0b6e00ba00ec2c306c9004e006800714b2005c52a867b14ad004642b804c800300040088007001e2962000ca59001a004400387d7002600740138a570cf60bfc1f08a61000203041de80468003295426a84df0b6e19e41bf816d0b7a056400084b30a4a161c1ac866b00f9009e530801d001a009c13c82730bcd009e52c801d000e1f5c0138a570de600342db87ef07860a9a013c01d001a2984013827304f2179a013c02701820a9c00e4027800e295c34b8a5500ae296453087d7001a16dc1c1816d004e014c03b8524804f0034003801114b2004c00e8a570fae16dc1c1816d00be298452a80570966059403a83df01ba14ac2fc840105590076008801314ca001c52c805f14ad004e0038a59002e29543eb800d0b6e1bcc324836a8023003400885b70bb2295a008ca550022003452c801d000e005c53087d70b6e295c34b80290a7e14ec1de86e70386181417c866b028d0046008800d0b6e176452b4011803a00440038a590dce069c5308a5f004e0bac1de80130182189434684fb0c5204040154013801a16dc12b4011800e295c34b8a6114be009c006801102da181c2df827904e6179a008ca550966015c530816500ea014c15080130021009e52a8a59003a001c00b8a610052295a012cbf700472f940e08032803b00741328a5f0c6e00342db8256803b298400e8a6514b21bcc1ae8a56803b2954256800714b21f5c00e827714ca00342db8a57146200fc1de80570046150429e802514b2001c52b8a5f00ca019a012c591004e030431283dd00c205b426d844f0846271c0c982db0222040411d85f2804729640038a570fae007452f800d0b6e18dc017401d800e296400b8a5514ca07fc52b401983ca0c440a44007800e2974530800d0032001c52e8a5714c2000c52c894b03fe295430a8156803329940d581ad06f618542ed8a54800f2964001800710ae26fc00685b700aa0082003ca610656001c1258a5503fe295a003ca590286006452b8a61076e0cac001800d0b6e08740038253032e034c02780c100c5001e0118035000d006600c85db0019006652a800d0032007452e81ab14c206b41bd8614803b000c00e89bf001a29642db885700aa008637381610aed0046530837b0021007600e8a5d0006009400e8a5d14b2003400c8a610a860bac214829f0041009652f835e804324d442b82eb14aa12ac1f78543001a10a40d681ab000616dc3ec86e7088601141188021026a1a740a9814f0b6616640c08217023a10bc1fd82d70c79008642b89bf005a008c27d401d8032003452a81ab14b2000c00e8a610a8603c452f824480230a840088220803b29842a1842903560d7c52f82a10442004200cca6514ae07fc00e8a5d14ca2964001869f14b200740a18019026a2974532800305ee295c25580308033007452e8a5914ca000c17b800d0b6e006200eca6514ae07fc52a8a5714ca298452c80030cc60e2c46780570042295400e824b14c100864a589bf02b20e9200eca550966295c52c8003001a16dc00e80570716299417b894b137e215c0ac802106ca06bc44c8883073a028c2f9897108e1007653282f7003100360128a59003a005c52a800d14ca07fc52b401d801a299400e802514b200e452e803d088e106a01ec00d14ca296401287550fae295452b804b14b2007401c8a5d07e500e60068a65007207fc52b4039801a296400e802514c2295c014ca5514ca1d543eb83bd00ae012c5328a55007200a451887550fae0d9401e819302b20be406386310696025c2408165023a0e4c193876b000a028c3b9809d0d31012e27a895712aa14d40928159014600143e7403994ca147c15286fb0dfa0222014c7550fae069c37389c704aa))) (q (q (ReplayFast.packedGroup 4 0x2452b835714c900260008a5500da001c0018a6514b200244a5800514ae1d7c1c5819306ca05641e5896c8013001c0028a6514b2000c52b8663000209ac1cd856b119e172c00d400794ca29643aa8005001629645328755000e13d412b4007801200040028a59000e29841c0839b04f608ac532875506ca0f5410681d504c1002e52f88c50ab613d412b400994ca29643aa87d70dce00040e185d0800f001452c8a650eaa002452c87d714ca1d5437380c7000e0002004ca5f118a156c27a8256800f0c645304005800a29940ff8a56800b295452c801714ca001452b80030ace252c3af81b11196056416981af0efe1612002ca610002299452c8a55002e000c52f82e10736295c03680d30bc21a7a000c007000a296452f85f7125a295c0008a5d001a16dc42b80090b221b9c4e38287015e04dc20581ae801300040098007000a296452f85170012297c52e885714ae0bfc2288049040607ec46183c900761db42dd40098026001c002820f052a39ac0048e8d14be29640008a5d1c2e295c02f800f10ae396c197892d1bae0cc45f28315199a002c6c18a5518fe1274116830b067e007c0da83c7013e099c1e881d307b20064742830f03a212bc6f080730172271c01b80248013004c003800514b2297c52b805f06562982002c00d14ae) (ReplayFast.packedGroup 3 0x2c530400394c2000c002800700020bac2a1839b14b2003452e83bd04c60e1c0698a56801b295c52c80d302e60c92005c00b14b1002600a85e6800f001c000806d14aa295c00281ff0bb6298417a827c800f296452b8a5f001a001c0068a61000a295c3af80010d3e150c15e8256800f000c0038008801b295c530800b86560edc00282f50a561b9c3ec800101a61884313862501820af429d853f0d4a000c1ef850904fe1d2c1ff81bd05ce295402882f90a1e0aea004c01707fe2952003ca5905fe1f5c3a583ed014a029c10a400594c2001c0018a59000a29940048a5f142223142ae8a568013001452c80070006)) (q (ReplayFast.packedGroup 1 0xc00581ff14ad002e0058a5500da0002005c00314ae00143308a590dce034c27a831e8007001c00081670006002c1ff8a568017000452a806d14ae) (ReplayFast.packedGroup 0 0x453080050006001c291826d04d20bac2a583f70a56143400484f88007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040020000000200020000000000000a0008000000460000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040020000000200020000000000000a0008000000460000090000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040020000000200020000000000000a0008000000460000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 54, 58, 87, 101, 103, 157, 173, 205, 218, 230, 235, 250] 0x4000840040020000000200020000000000000a0008000000460000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
