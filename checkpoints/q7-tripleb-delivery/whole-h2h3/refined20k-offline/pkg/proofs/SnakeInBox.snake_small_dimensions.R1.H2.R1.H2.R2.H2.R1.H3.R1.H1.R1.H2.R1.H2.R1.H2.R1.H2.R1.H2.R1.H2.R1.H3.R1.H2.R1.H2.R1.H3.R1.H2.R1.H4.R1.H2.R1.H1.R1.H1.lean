import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c17827)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d639c718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb255d2b8)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c436851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c31847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4781f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x104151) (leaf 0x1da394668c5)) (.fork (leaf 0x1762d459833) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xca58d240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e821) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6565234)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043f861) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822c456891) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1cc31853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12222408809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744a88d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43b839) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x103145) (leaf 0x5702e)) (.fork (leaf 0x16629c51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbf57723a)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1d239c728e3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be35c69897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xce595242)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842c851) (leaf 0x123896))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2f45688d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c234466851)) (.fork (leaf 0xda1ac2682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2744681d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c23746a89d)) (.fork (leaf 0x104a07) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214427849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc48831) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61dc3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x101147) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16625c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc4d82302)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1a433847) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ee3a473867)) (.fork (leaf 0x11218f) (leaf 0x13b846))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbd5732e4)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1b235c6a8d3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1541a815)) (.fork (leaf 0x1111a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x121812)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ca334648c5)) (.fork (leaf 0x1c61cc33863) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba15426845)) (.fork (leaf 0x17e2c4578a7) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x10c16d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822844f891) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da344668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x20220430841) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa25449815) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc8589310)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232462889)) (.fork (leaf 0xee19c23827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e88d) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x10c145) (leaf 0x73066)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de39c53867)) (.fork (leaf 0x16228448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc157b2f4)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13225c4a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122894)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a631c61883)) (.fork (leaf 0x10aa13) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc2a835) (leaf 0x106605262))) (.fork (.fork (leaf 0xba14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2b45288d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a233464851)) (.fork (leaf 0xfa1b43584d) (leaf 0x12a824))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb355f2bc)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13a2544681d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235462895)) (.fork (leaf 0x1021c434831) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16625449883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1a433827) (leaf 0x12581a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15e27c4780f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbc5712e0)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61b435863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f81f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846e8d9)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c6b8c7)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x130830))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc53827) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13e2644b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10716d) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1c22844f899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11b806)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043c861) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622b448831) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758730c)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744a81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x134838))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba354698c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x107145) (leaf 0x6704e)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x16224446889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcf597242)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b42682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844f89d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5563234)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61d439863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x109147) (leaf 0x14620c11803)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11f88e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1181c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b875) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x87)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c63867)) (.fork (leaf 0x14224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11d80a)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c728e3)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xcd593242)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc738af)) (.fork (leaf 0x17627c4d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c48821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb956b236)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a23346584d)) (.fork (leaf 0x104169) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x120890)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110619430))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea35469895)) (.fork (leaf 0x108a0f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e6394718a3)) (.fork (leaf 0x19626c45883) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb155b2b4)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x1d22c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd159b244)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb2d5e2ba)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17a2744a88d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c434851) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13625449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc357f2fc)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba16c2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc35867) (leaf 0x12c828))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1422744c821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e23c4580f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbbd702de)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19a32c6284d)) (.fork (leaf 0xf61b435863) (leaf 0x128820))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61ec39853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcad8e240)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda17426845) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x10616d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6d66234)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2022043e861) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e22c456891) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc758723e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b232463889)) (.fork (leaf 0xce18c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4768b1)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023f44087d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e636c69893)) (.fork (leaf 0xde19c2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x105145) (leaf 0x5b036)) (.fork (leaf 0x1c629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61ac3182b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac728e3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xced96242)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842c821) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e234466891)) (.fork (leaf 0xe21b42682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c4e891) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4d62234)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746689d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4568a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba35462855)) (.fork (leaf 0xee1d439853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x104147) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b452825) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11f80e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xde19c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778e9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10c177) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbdd742e6)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c6a8d3)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1171a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x121892)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d81b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xde19c27847)) (.fork (leaf 0x1de2fc588af) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1c22844f891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a23346588d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc31853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x120810)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12681c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1422744681d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a228448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1722c454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644b889) (leaf 0x140850))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd0d9a244)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c631c61883)) (.fork (leaf 0x1021842e851) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda14426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2b45282d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11a804)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23746a8cd)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625449883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc4581300)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b23544c859)) (.fork (leaf 0x104177) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846e8a1)) (.fork (leaf 0x112a23) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac668cb)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe618c29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c31823) (leaf 0x124818))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae35469893)) (.fork (leaf 0x10a16d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb7d68236)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x20220438861) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61dc39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x17a2844e88d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x109145) (leaf 0x6a054)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c63867)) (.fork (leaf 0x1a224446889) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x101153) (leaf 0x1de3ac738e3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1422741081d)) (.fork (leaf 0x1722a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1661cc1b833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x122814)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 41 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 57, 89] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0x102175) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233448851)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844f89d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5d64234)) (leaf 0x1ee2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d63346584b)) (.fork (leaf 0x1d21c434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b454831) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x18620c21803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc658523e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xee19c31847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2744d81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43b859) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x102145) (leaf 0x5602c)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11d88a)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcdd94242)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca33462845)) (.fork (leaf 0xde1a433863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba334658c5)) (.fork (leaf 0x10a169) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2844e81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea35469855)) (.fork (leaf 0x1021c436869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439835) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422644a889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd1d9c244)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2abc387810f0e1904561598aae82230454088870a8213042455742b5956a129419a42b3822e044c385426d956a12b419a40f994fa09b408d80f9025d0ac655884ad04d50abe48d8ac682173cc40a48f3282130424085870a855b1dcc3b8812a853b22bc14e42ab8cf62d2433e42a98ede1db409542a7957225fc53e89bc8547040c386429d915a04aa0dfc1bf15610a66559879d16ba1e5214bc64f1692193214ac82915710a4e4808b6f11f5091e69a82471a6d0a4655a828f16360cca147c33715690a2e3b48aba8513052429b4287955e1f44557859314161c32142c2eb05ca04a2141cab102b6129c0b8411b91f2046c47f428182b610fa13fcab3029e08da13ec82511f109b64808b6511fd09ae0dc8ab084d3261c4c4812a84b729f455d42518db6262435b4249956608dc581823284870d9c1b18128845b0bc40cc422b867a0d0c09642299ea63d8a0c7c18f1b2d089e0c78d94844b063c6c94221831e364210fc18f1b1d058e0b18cae843b058c656421982c632aa10bc163195108560b18ca682bf057c650420582be327a101c15f193908060af8c9a83ef057c64c416182c2320a0fac161190107ce0b08c7e83e3058463e41ef82c231ea0f5c00b18e507960c48c2083c3062460f41df831230720eec189183507360738bfe82e705cc5f741b382e62fb20c2c18517c1062e0c28bde82d32f440c58169178506c60c58bbe835f2ab437341ad955a169a0d5ca7d149906661ee83ca832f36a44148daa831f362c0008d8c830f221c4458ac682e306d4558416f94422ac40328ab482d72abc3898b370e21059e5fb8bf90147028c55b416198ee04d463c415f992a325c0aec15d0dc21b8c559816115710576558815d02be2acc3728ab882cb321457e8c8682c7328c0a18ca481ff31946318af7187503a607f8c4e8017002c62f8c4f02a6002c0b6818918be03a46088c211866002c0c480e718be03a46308c47189230ec6178c1f031e303a0a9cc2515ea309a074cc4f180e2bb4604400b832e03a40c48c2302da30540c38c0502e62fd40b2816302ce05ac0b7815300163d847af8b848017002c5c9415382a62e820b7c16f175505ae0b58bb882cf059c5e4416382c62f620b2c17117cd03a60c4816d01ce05cc0c28c371872309c6108c11182630246008bef17c206640b4816517822f0c5de8bb101d22eba0cccbd10cce2f320cbc18902da039c6258c4d187606346198c211826063e5ff8bf715ce2fe20c6cc3b184a2bc4613418b83162eb40988bae831705945d84189982e04e460c416d81ce061c60140e78312062c0b6816902ca2f4c5ea8bcd17822f0c5de8bb101ce2eba0c5c18517c506260b98bf0830f061c0c2817117c9061e0b98bf2830b2f6c0018bdc82e72fa40998bea82e3058c0b68bd682c7059c0b18bc682cf05ac0b38bb682d705bc0b58ba882df05bc0b88f5f1eba2e0a0b8c00b172105be0a98b9e82db058c0b48bc482c7059c0b18bb482cf05ac0b38ba682d705ac0b68f5d1eb62e020b6c00b171d05ae0a98b9c82d3058c0b28bb282c7059c0b18ba482cf059c0b48f5b1eb22dfa0b4c00b1719059e0a98b9a82cb058c5d1816502ce3d5c7aa8b7a82cf002c5c4416582a62e5a0b1c16302ca3d647ab8b7c82cb002c5c541639732054e5558b9480172a9c5c3400980122cd4005414b80122ccc005414980122cc4005414780122cbc005414580122ca4005400780122c5c0054005800a2b5c0034143800a2b540034139800a2b4c0034003800a2b44003400180022b3c001413580022b34001413380022b2c001413180022b24001412f955a2aa4561412d95562a9c560412b95522ab455f4129954e2aac55e41279532002a092ca930015048e548800a82432594005411d906e001a08dc833000d04664188006822f1bf400341158df6001a089c6f9000d044637b8006821f1bd4003410d8de6001a085c6ef000d0426376800682071aac00141018c0e001a07cc601000d03de2ff800681eb17ec00340f38b72001a078c5b5000d03be2d7800681db16b400340e98aee000a073c5750005039600385730009038e00385710009033e003856f0009032e003856d00090326003856b0009031e00385690009031600185650001030e0018563000103060018561000102fe001855f000102f6001855d000102ee2998008817314bc00440b78812002205ac2e1000902ce16f800481630b7400240af85b60012056c2d90009029616b800481430b54002409585a60012048c2d10009022e167800481130a540004087851e0002042c28b0011020e1438008810305c4002407f82de001203ec16d000901ee0b5800480f30594002407782c6001203ac131000101ce096800080e3032c002406f81920012036c0c7000901ae062800480d3030c00240638182001202ec0bf0009015e05e800480ab02e4002404b810e0002022c083000100fe03f8000807701ec002403780ee001201ac075000900ce0398004806301b4002402f80d60012016c069000900ae0178000805300b4000402780560002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x322a0c5ccb11969059e0ee81b902ce06cc0c581b106d50c2e09980ab061504de09a818102aa04da1fbcaaf140e1b2c3894315847604fc18a830e87c704d416b430582660c2a175cab3029e0c12172c9cb139a0bac172428194fa2ae45408a8305022aca128c13504a1068624e8147089a0d242634009895200241fd85430a9d052e1f1814b090a14f42a5419f955e067c57d81a0819b04e406643f58e6e2ac21f9c43f15710fb639a8ab0871b0e3455b43eb800220321f4c9bf15710f9e4e38ab887b7270455c43d9937a2ae21eac9c515710f260a5854a8537000414d4145828a25aa1e3c135026d0e2e1c58ab6871f0e3c55b439187222ada1cac395156d0e4e1c98ab6811b04cc04643c5826200e21e1c44115710f062248ab8877f111c55c43bd888a2ae20bac14302e90eee0a384c6836f06dc55841a5834a2aba1dcc19f155d066e0cd8aae8347068c557428d826a1ada118c231156508ce1198ab2800f001c1464235846a2aca198c33115690ed63888aae87671c2c55743af8e262aba1d6c70d155d0eae0a58a9c86730ce455a432f865e2ad21ceca5515750e5e0048aa486f7293455d41f394ae2aea0efca53157506165278aba82a72854190899480a301442cc8aae81ab07cc06a8c6d18c61a4463240d586f6077c627815303be313c1bd80d5030a310461481dd0372059c0d9818b06d606c45dd8adb1779054e61d8c3f02a6061206acc2501aa309a1c4ce4d0222393a1c3c7d1007906760ce8aae870b0bdc17f81288707037406d812887032ac40c0815502e10dfe672874319cd0dae1b58bce83bf077c62b4337866e3c9a1bec3371e490dee0ef8c5882cf059c5fd41b98372302a1bcca1913ed0dde7808f0306ee12d455c43779e02288c78143459bf60d146fe41b582660d9c0da43759a6a1e8469b437384860f841e8437195621fa42cf873686df35c43f78d6e86db350c6a28d351a6e34a458a8d20866b0f2457783d285231fa43dc41eb895e2ad20dec1bd1561078655a82e707fa0a420e6cab3047208d20c6c3d707f20f4a0c4c4ad02f611fa0b6c84d0b1621d20b2c0e905bd058e55780e904c606720b0c3a1156d057e19a8ab4828304c42bf40e982821b2c55740e79bf60d546fe400b82ca0db40b1815f02e6324c0b081e1039a002c073816d031231cc6318c75184a06340748c2718ca18a45fc40e997fe304c0748c2718ca196c60440e99842303c60f8c35188e03a462d41cd839a30bc0f580ff188507860f580ff03c2311c62e800b18e90db66588cba82cb333c666836d197a059465f436d82e6323c102821d03eb32c465c417383ea0db40ef8c5d02e60784624436d98e2077c62b8c4f18de319457c8c6283bf05cc6228c43031a06160b48c2a82e705a40e68c3082d3077c1b6836f02e606141b5816886df059c5fe436d837230321b5cab506d62f342d28bca86d72ac45e6806717950d966be80071afd0d866db80051b710d7e55a8dc505fa371a1a9ce8712c63a2219dcef9142e3bda19bcf2306423c82199cf4302963d120f2cf4b00123d320f0c1cd186a07940dc816d182107360f0833302ce0732199c1b9181d065e55a8dab1b52065c1628ab8845f08bc559415182a2070c0de41b9980e17dc60441b5812e023203ccab1036a01e40dc432d8c1618340954237846e2aca148cab5045604b402c829086532aec53e897f14990c9e4bb897902550c963878aae8647017c197432194ca2aea07ac67f01ea0c7e345812e8637079c0f48128862b2ba41084313955e05ec188caaf027e070c0d1430f847604fc109430d8a1208fc107430b83d20232184c483090e2b12183c885111e04ba07ac67f01ea19ea182c23b04690c0611e812c85d71a943538ac685cb27444e689cb139e04bc34f86a1158d0b8e76b89d31db10b86502884713e10b7e1068ae504210aa63968ab0849734d41258d3684f72ac455a82c7095a0ac419781b50122040603c812c807b1dc43dd403594fa2a0455c82831565009e55d803d155e009c014c7d10201009e013803d006a00a4012827b155e282c5588ab505220ccc55c84bb12fe27da14cc611127109ee5588027006a00a401282c6804f00f45578a0b004d06b63f387690f7d04563e887ba804f00f455787d10202009a088c91f123204ba084c847131627c2080c60f00831fa43de4027807a2abc01980410006009c0128131156a04043e88aaf02120454088827b156617d454087950f2e1fbc3b782a9035a0a62080caaf0fa22ad4557827b15661f9c08041bb95fe06ea16ec29d14990b6e423887485b30ccc55a42d199d63402155cd35048234da151c903168a23f214ccab9104a0b420d7c29d04f906b655881bf160209aa088c111155d040655a8ab30bea258c0808ab315022abc456829d05520a8c3c9410182021ba42b385a9035a0ff4155410195662a0408d88ff11f204bc08082990f3205743b682a9104a06ba16bc6bf0d6d0b5636d89bc85a7245c56342d1957229f413489c085933c2c0a38f0c84f70b4455c8ab10c1e0b2413d87bc85932ac413582b109760b22168cab102b606fc13d860f0f790b3e1e68b2307910b3670f8e3485973a540a28e9685873cb416142c9941625fc4fb42c7956a12b4199410b82163cda161c10b1e690ae64e689cb158d0ade3408b3d0d050ace55787d1021f)) (q (ReplayFast.packedGroup 6 0x183424c45278556350a292c9fd14062b1a28fc0cb0b3e03d223ec47d1dd11476253815702e1146e0db8b09037d0bce69a82591a6d0bb617682f30251146655d876915020dea28bc7691565144e632869118c5144607486c90425143e3b487e70f7114364b784831335141e0b38377042a0b44142837f19a5141619f83411589140e11582bf067114062cd8583028113fe04c823d042513f60ad81bc89f71ef43e0861f055913e66f38ab51c12382c27bc3451bde13d66e98dda89e7381470383451ba61022212c10b06fa0b0c276416d93a6116455c400b86ee10942798cd109e205b400544f38362002a278c4cf1979124e75184931d490dde64280e9190d08a61bb8ab482cf059c2cb822889df39e44ab8e7689db3d040f2416d82e6035208ec58b02da047443b447f894a11fa275c37f197d13a625283f289cf27844ef812e89cb017c271c0430789014e346868f158d009e01380530789138650589fa89bf21dc08e887489bb0b0414d44db869604b2046c0a70119136639d812e89af33940eb8ce683170dfc0b4ccd306a503fe0b480ff0315058e362816289ab376c6f744d399ca1d3c67344d19dae278476c44cf99ca072c67344cd9d723b2a265cd0b1a25132669a87ad1a6d131e50589f085eb0bec17a8128898b33943a38ce68987366440f8d9a898329f42918ab8897f0a34095408f9c8a396a046c08f011905e60308178897b0f841e540f1875a03c41d744b99d7a3b3c77044b782c204b2258c3cf163e0f2a257cd131a510ece3aa83b28953162c0954113932a044c4ce44a38b0a0502250c685168a19fa24fc0d701b204a2119c23115fe08ca24ec1410255126e24a82ac893316240a0449782fa04a224ac58b0281124e4c78aba892304f4247c157078d123640983ea891704a418d81368907273c4e8812e890305ec08a8aae88e32ac42388282809b2abc0e3804d033d06ee55881bb04d511de190818488e7281c4fd447184e609e4562446f8fc21f1c3de446b85420a6a0bcc04301b205e41e244618fde1ee20cdc19b160a0672182c1c3038e04b2049c0930609117e5578263027a0672211c97b12fa04aa20dceb51d99106675a8ec884333aa473e8218882f394c73344159c52390a207ce291c7910367008e168817065c6f544099bae37aa1b2cdd71be10d7e1b2835e880f34ec6a744059a763552201c3371a4910066878d2486df343c6954285850a34021b0ccc319b907be0f78cd686a7330c66b421f86a6087c20d8eaa86a70d4c75b421f843e086420c8e7e843f07c420b8e6883e307c420a8e5483e307c42078e3e83e307c42068e2a83e306cc2058e18836706cc1b78e028367065c1b08dec832f065c0d981f1043e36820cbc1971bb106ce1ff81b30812359a1ffc36b080e35421b5c33b080a34f219dc3370806349a19bc3370802344219bc28507fe340a142c21506d633b210ac1ef042a33620f7c1f703de331201cc00f001a04c402f828500710cce3f4861f0f710b5e09a897d0ee20b5a138c54704e105a60b48422831705a4629818b067631aa0fbc16903ee0ccc62a42c985920cda20fc41f066d117676a8ee688b73b4c77344539daa3b92228ced31dc911367588ec288973ac476044499ce60892223ce4b1cc111167248e608887392c72f44419c92397a21fce1f1c6d10f66fb8e0c887337e470644379bf2383a21ac2171bc5063e6ad818e886735740c7442f9a66351a216cd311a8d10ae6998d488853342468d400b801633e2212c00b19ed108e62981f682d3108c0b48c2c884730a462041e59e76079210ecf3903c9081679d8f3e83eb3ce479f40d581aa33820d8c0d519bd002e06a800b19c505ce0d88cc681ab108c0fa821d040a03540b98c90884706c46654421836233220f2cf3d03c9042e797810a866f3c7419b437d9e320df2164cef50591107e77982c8844f3bc4113441d9dde089a1a9c41b1d4d0896742822484433a0c11042cb9d020b2c1a98e8e85970b2c74e441b8832106c73d83531d15106e1658e988833399420bce51082b38ec207ce27081b3854205cdff06df37a41b0c1971ba9085e6d382168407369410142019b4608021afcd9f03e1065e10f835f06c236740cb8dac86c30d846dd435f86be37220c7cd6d031d07766b581dc837335a40dc43659aca06ca10fc409043e0d946b1836f1ae50d961b28d8088133534203cd39080b348c201cd0d080333fc1ffcce906d7335410ac1ef198107de634818a83df0cec1b5821503ee322463381ee86d732c4659433b98a20cce6148c3c82cf2ef40b342299776059a0f2c22903ca0ccc7a441e583ca3d42114c22906760ccc7a3433b83ca3d3a164c2c91e120cec77f42c985923c4a113c2271e0e0cec77e422785923c42112c22506a63a4a112c2cb1d41088611083531d2108861658e9e843308641a98e8c84330b2c74d4217842e08640cb8db484330d846e1421786be3742101c203042e065c6d9421786c23702101c35f1b9d08061008203032e36c2101c3611b7d08061af8dcc83e307c410081971b5d08061b08dbc83e30d7c6e5418f831e07c41b78d7a83e30d946c441dd844e07741b78d7883bb0d946c341b9844a06e41b78d7683730d946c241b3844206cc1b78d7483670d946c141b18362086406a8c8d040506c66588cb68317062c10b820103e2) (ReplayFast.packedGroup 6 0x2ad22fdcabb12fe0e7212cc6531672195a12ac25904aa04b22fcccfb03da33f2293cab31a4234b429341ed8ed607b455945cd9d96395c2e645f58fd213ea1f9ce5b07e517ce2ab8ece8be31ddc2f2449782fe125a2f7c3150bcd17b6203835e8bd3103c20b45e7860204b404e82128bcb342c1558d1309710f3e13184fe879b0f4459083ce81a70ff406983cc8bc70ff406983d08ac322c4453856107a1178655a84ad05f20cba2efc94312ae0f4a2eec5d9189e144c10a45db860208da0fbc1f70bb3309430d8c26822f345469481168baf12ec6f943f384420fca2eac847109a04aa2e9c75b0eba04aa127c22b049e14120fbc51303ed174607489948b9f06e469f8d528b9b0b2c75c406b871a01ac1ca41b98a6206e21afc53106bd077629881dc886714c4219418f8a62063a205c531081506ce29881b280a7296c02943f187e22ada025c045009608ba2e5c0670b4205c2265cdf509f10fd66a1836d06ea132a0b6c45702da04b21f4cce50eaa339a08bc2ab1a7d03c60788117075d0f6655c83d916e20fa21f6c2e31db9039e6fd8dfd01ce136a0f5c3f507da019c0f5832e8b9317040b245c7800a04ba274c4e91571171605e80c10d7e1b6421145c3956a08ac13645c1847e08e456245bf956a0ce4570815e8b7b27fc50d89fa8b7737ec1838dfc8b732ad42598065065d16de55d88b106f514c66b082671abd035629880d50b6a336a06ac0d519e516d66728ce719a62c3466844b5896a2ad22d9c6170931108e21184be8b630c841c8452d83ce104c29645af813e098c0d2c20b161e0822016c02d034916b64ba84768b57022c04a83928b5302d405783928b4f02b41c642bd857a0a6a068c17f01a116964cb8b611335168e558817b02e1167630e861f0255033655a806507fa0cba031c1c9038a2b1202ac12d0602027401bc06300da0154066402f805e00dc0db4599997e0d845578cef19e2133c66883528b2f0ff417a82ce8b2b183c3e2427d915a09f2157c913055d1646557873b0d8a0eba2c2c95f12c60f322c1c5a3065d16062d182d88aff3b74113457d84222ba410945739a6a095469b454b956e0e4c5748394885f142c1e4442b885e10ac69a8d371a5a348458a8d1e81ef194407b864e824726540918998889b186c3dd444b9bf622346fe4225844a1132100c225089506e60dc8200836306c4679453181aa33d2226c5310899085e2988ebe8407080c26182171bc914ae1018de08977080c6ef44b5896a2ae451084bb1561148e5478523156512d625a8ab484cf099c3ee8aae84f7152c13d44ef818613ba270ca2112fe138228fca81156629f4260852a89cb032428f40d181a2139228ec1810a3912460bb849085ef0bdc2b94529909a14a2247c413091d146e28d8ab086c310841b0457b94fa07ca2bcca8103bd15de2088413025115d63af81848ae7104426e42219cde08821e2c061078914a62d085288ae32ae44e7882307b515be07980ed07e915b62c0814088931124225456b842a0a1416884cf19a1159e2b38ab680cf019c2d28ab080ab015402b820e89db3acc20d8ee30592042c27682c306fa089c76e8edf05c63b1c20c45339cae0b2e2998e6b059508ce1198ab280db01ac038820e80c7018c036820e89b31cfc26c45698ece1d940954117822e04ba2b3ce4d074e393a2b2c7bd16b61eea2b1cdfd1bf60d3c55a4417882e08620d1caaf034a2b740d1456187ba2ada2afc7b916961f0217ec2fd15691576058812c8ab72acc68f8375097334a469f43f3883a14c425c415182a22ac2125c049038e069a123c24b048e2b12180c23b06010efe1f980a1077d0db66a2836d1a3e34a22accab912de120c1ea42c585420c7214ac2c50529155e2988ebc833b2abc0be819c8aab12b40b8455396320e422a8cab9094e0efa22bc45713a62ae2247c181091d153e07489928067068c01981008a9b019416343e795720f9c5aa83da8a972ad4558805b095a0b6401d82b0833b2abc244819c8a93265c5a7899c833b013c0ce453582ae0fca1f5c82507d508c629a87c10ed22acc11a8aeb0461151e09e82630415151613b81708a832adc1c88395012e0a84094453f813a0e420f1c3e106d212c20edcce519ce076c0f1812c863f1a2418f453b833a01ec1dc407d841601f4107414d827605341e34539955e1b2450383ac80cf019c55a42c5858a2ad229bc243097914d63f787e50469020e042808304d513be211848c8927252c4aa8ac6889313bc2244219892613bc10c421f86ee124c27781670986087c76642cb89de0b2a210c37708410d7e261835e832f0ddc2618167032e37c2100c4c304010dae1bb816706d63552101c4c3040510d6261843483630ddc0d8417386ee05ca06ac37701a9102e0b383770986102a201c37702ce100a19dc37702ce0cea0d9c16706ee130c0d98e1683df059c1bb81ee87ff0ddc0b383fe8853059c1bb836b1a9d0a161bb8167050908561bb8167042907de1bb816703ed03fe1bb816701fd0cde1bb8167066e34aa20fc00b085108a6114841e859308a416442278452089a20ec22908391136249844c8897124c225422189de0882112c4ef1cea0892299c4931d5914c62498eae8a5f185430b812a875725541d5452d82b20f1a199c3330fd204ac30e87b88067067401981a28a572ae40ad82348a53))) (q (q (ReplayFast.packedGroup 6 0x7b43af8638823b047409742999286229c14c460b838e016c0dd45979a162acc69082ab0c6106e60fb842119b6191c1a982d10b2e342c19d81b90c1610120f0c019003600740f04601844e180476f46b78fa21ad62c9832489b70d5426d46b393a20f6a12bc7ef04ad146e0a7851a8b2b1f9c3b485948c4f07b408a44b185ee12c21a1c2cd0881093619e8343049905a66908ab3022e1794168862702d1092e12585e6869b0c041a685c08d6305ec18281c0879703440944253893e0f2a126c25304991abe13b8380831700a466940418842062c34d8cbd19b61c1c0208cd28d5b05741ec46ab852a03320a6c14d057e04b201bc301006e04b2354c30105bd086e10d822304211a9e3e8852e8b2b1f442ca4035950200d413b8ab28af32aec3b485788aa32ae40ad85508d4b1a4c0948061050514be29787ba83a3074409646a38fde1a8234ac05b05b115b6139856c81e71a5409783250b3603cc341445588aa113c562462f87060f420dac5f7036a04a2138c2cb0c5e395a057c49f07a1022e057808b04e114862908279001109c655c815b077909be138826e8d431f4430787bc8d3f28044fd469d84ee0a0a349c1830d25095e0ae872102e1094e12b825302591a6e0c584f10c8d146e0e8851a814b022c052815e806f026401b4699815a0c0234bc29502bd12e668984b90c550626244818883170d84323818b09c909a613483ea8d2b033c07286c501e2264a349c181025112c624f84b08d1f1d7c3e5868d8f762d343e0468b9a7e0772344c40103ee194a343c69101f51a1655d876914fe17ea33fce09087d0dd62f6837506ad193e07381390b75185655a8de7068a193a0f2c2430c29042e08581e48cfb159c20b43e589120f92330c4050cc206e21f2c04f07c9032e06480ca8cf714ac6f946658cca16ea15cc2b9158e28344cc45319a9618aa0bec17d0a6114ee29d812c843b1aec14641f583ea087233cc23f0421193607f83528c43382427746179c72103a30ac3dd0c25180675984188b8b374c1ad45979a16344c1b7864c8ab7391c72d435b86ca188c6f3840886af342c19d85ed0c1608ba127c5c106b60d5a126c24f049a1412219c0c50eda1712101c4330405063e0c78202886b10cc21a4205831e10d2085c10b040907d608581f4887f185421f451d8c2a38ca277c6151c6106c60d8862081ab035431041dd9ab20772272ccf10c2d117e3008aba885302fc277426f84ce09ba203c51d15610fce272855a822f045c2ad435f880e0d7a1f6ce4507e502ae1c180ab0b2d0b9644382e5028a0ae214dc2bb053503b629780ed07d90c2e04b830a846b2abc0bb845e845f10a41af4057845e015c11a466b9a7e1012272c66b022d02ae05581b486af0d5c180436b9c723902065c0cb09c906e61b581b88cef0f8412184b089870c7c26180f48ce30b441b7440788060aac20342999092257c14c45998b32185a311ce070c4519b63f2855e8cd7198469f43e587ca0c72334cab119a6133c0d946678fc21efa332c14301cd19861ba8d208cb319641af463b8c762ac2123c56306be091c203465b842e3b3a32cc635080d194e65f8aaf1562334c26786408c9f37bc321464d8ab60aac69f41cd956609cc0e6464b9aae07720b6ced702da3b622b4c5690fce157a2aec03b0ab9191e67786168c8b27cc5b989ee8c873814311435786ae1702320c35305a118f63b4855e8c770c140d14639841a2bec107463785a2345214bc0a3052d18d61688400889737ec6fe844b11122b1a319cddd1bdd18c620085ec8c5f3904316ce050c4638b2304cdfb069637f2279c4f30c45156e68a8d1f0ab634a4304462b9aa606e21ffc3ff06bd0ade2fb82b6817702ec282458f8b1e21da314ced709ce3b62239c97508e5189e3f4829116b21ef2312c84d0559102e20581b3081a17f61a28dd28bf3102420645d98ebe1eea2c8c6d9051915fe5578a070b2113ae6688ab103de13aa212c227084913ae16884eb043113ce6f38ab51bba37bc279439792c20e5a2b6c239046d15ae7708ecb0afe1092298c13d0a59130626081f289db08ac040c2670fa2020212acd3504aa34da272c31f09ca167c261cb450d090fb62b6812a86fb04e4097437795723b1476583ec85870df4161436984ce1eea10cc5f90bb215aa0f8c5fd09d9059e1b485d90bf214c410c84c302ce0ddc0f88e668a0f17e42ec8506843f0da42fc85d90a62087a206c3690819065e2fc85d90a62065a1b5c5d90bf20daa21fc369087d0b361b482cc881717642fc840a880717642fc8402867717642fc833a83df17640f743ff8bb217e41ff44298bb217e421442858bb217e414242158bb2085207fc5d901fd0b462fc82d0866f17e42ec8336883f17e420f400b8bf2002c6848d1c821717f408542c38bfa0b0a311c3691c3518862fc8d068c2f17e4682461586d23872309c3cb15e60f4a01cc1290706011c01c4611808e037401c41b38bf20da42ec8de7036510962fe82c90849182e1558d1e81032abc09f81a301020842273c16d0272139a304cd411a161002303ca0713e1181604f8ab68c0717e42ec81ef05a213c414244a38b36128a202c405037118063b8898d0b6d15d655d8a630ae917fe502897513e117f62fe8ab91e522a2c79545fd9e52148c79543699c222adc1b48e1286db34bc1b6454d8a9a) (ReplayFast.packedGroup 6 0x2ae42478249014e04a205ccaaf15661a8c09885870a720c6c7748ab5095a144c07f8cbd06a63acc73182d10b2e37742798e2d1c8e111c2248e5b0442155c72080b91cae30ec1658eb91da211742b5815b091e127c23e884d0b96126205ccab30556342c7598d210c2a38b47208e5705963ae476880fd197a02e207ec45d0bd207c205ccab51bce102a054c8ad1162229c5b788af0dce2acc02c860f026a02f462780ff0842035400580730d363464215852719a62ac47598975156e0f746908e631c4a3ba42898d4b070e1dc43258aaf197e194c2e9868d08c212041018489099e05a4685859704ce18ac15586d3009a0c446ee852b0296132c6fa84ef086e0b3404182a50542015409683010636027429f8209073a011c2d880e9033e0e6c211806302ba12ac2a18171005608b2041c48905e22adc1ee8e250a9601ac1c6816d025a027c04b8e39012a02c41d08c3b1c8a37ec18e8e4f032e111c72d80470c86112411081291c5a155c2358f151c82114c2088e571d8a0b2c767807b9d7215aa039c0730fd21dc42af4073915a22bc294812a80e30c7c09785eb0d0501b630685b30cbe096202ccb6f12ea016402fc75f14c60e7202cc975115e22b44538ee905e222c455b83dd0c2611ec23a86e716de01644538ee905e222c455b83dd0c2611ec23684750dce2acc5b7826700be07f404e820703f202e45588277026e05d42b0807107061ef423582950462095c55c83d902de09ea02fc05f07fa2ad202fc08304ce3ba417888b1156e0f7403887e90f79016602c81ed0da601cc3738ab303ce07a44538ee905e222c455b83dd0c2611ec236847516de2ad41fe862f0ac201c402f82a10d961b7c313829500da0e3455c8aaf03f60b5431d407383da157c5598ab702561a9c0988aaf06360a84235854b071a01ac04a81fb03460c143f48ab080b322bc45688a71dd20bc44588ab707ba184c3738b6f054e3ba4236853d0a860bc455b8ab3076e036c039824f047608f455a82d900b2019c09a85b3025501ce1db8ee908f611b423a853d0a860bc45598073076e3ba423d846d08ea027457481e1042101ce186821301d22ad40b5807b156a036c77482f102ba01cc1c1805f0dbe0a5455c8a2107b101ee03d8275020e097203dcab5156608dc07e810501520b64282807b045505ae55a8ee905e22acc558825704ee153406680650a0a0a540b8826b02ba05ac4f183d8854f15841fe8ab484bb141416c407b80f6001a0f0c0db1dd20bc455a825d03c22ad430d87ef020e1ef427682d883c308dc15381050b7e0784197814d07050a9e55c8ab50c3608dc082817105b20cbc510822b052a0a9c09f808107ee1c643de425d956a01cc03b822b00b1095e5598ab104ee1a74082824884632acc13b815d04ae041411b417587fa2ad205cc267114e3ba417888b1156e0f7430986e715662dbc05c88ad00ce09742b0844d0b660ab205cc6af1dd211ec23684750a7a150c1db8ee905e22ad419782d9052a08ac05c85bf0a5a0e0a05cc26712ea2adc1ee8ab907ce28844e983d902ba08c41e381750706021415085050172152a357c56107fa2ad212ec3fd156902ee12e86310a121412041c8a71dd20bc44588ab707ba184c23d846d0a7a150c3738ab31562020c1fe8ab48107158404180651569020e5588ee905e22adc1ee86af01060e0c1508ab50a9a152c05d838c8ad72ae476282e30ad51ba6150838c89bf04ac2ea832d0b12137c18f86508d0303a42d740cd956a0be4066455d80b609aa1c9c81f10f100ee033831f025e1a0412c81390fde028c2e5826b00f200ec2ae80a5072514e655787d90a71033625680cc8dcf1da43f3855e8dcb2abc50383ac897b3ba425e86d3025a14fc03185a78a7a0f2225ec9750da6169c1c8447d9dd211ec23e84bc8dc7027410446e1967221e2016c305025a00b4135416b838a074c0b5453f956e14241d1853e8b6721342d946df85420bda2c7cab1058e09ec09c8307825e0c1c2c745d38f9a174c346462f87fa18ba36ec81f072500c60de803102e118663de8b590f710f4612b8075960a06da038c61b0c320f42036c09d00d60e44043807100da0e0c03a82088bc70f842f145798af22aea288c1ed0ed21d7c1878ab282a714440a9460792ea181a34dc69b0b311b66035855d0729176e2ed8ab28daf2aec45385798af22dd428c424d8456093436ac09d0c711b4e190839c8caf195c32880a312ae0e3228bc7ef04ee145c2af46cf940a27c2320ccd115622abc65e837f0c810b564c18a2105a91b3648a891d158d0fae40983ea8d972ad414d829f156d16fe55a84a505820cba0b3c1671c4909463b8825086bb3964165405f956a0cbc02f846b02510d66152831c80b316fc16c805900be04b415d81288203099c107403b80760402127c23b047a093c1ac835d02590d1e1a385c087970e141e546c98386053c0de460b956205ec256860a897f1b6c25f46c784c60c0401b813f05bd1b0e55884ad00ca1aba2a9cab70aa60e3a034cab700e2154c034469b88422ac46698cdb0d350fd668985271a5e0fd2034c07100d20e3a1f9c26703da1eea19bc1f70842336c3238d15066e0fcc0dc46c18826104424f46bd8b26285438b466186761982117cd21045d076e30e87b883a3339467381db155e0dfc55884d703a11ae63b4837a8c63)) (q (ReplayFast.packedGroup 6 0x28c00285ab007609b2083cee9156a1b9c5598041156205ec2568107109a162c30f814100ce06ec0e5858b14161f443628716820f22b415687d10d1903f61f085af013e0414284850b0da62b140f683f90bce16ac2f0404181d60102077c9750da502ee05d8aae81d72abc5058593056502ee087868d0b160ab2054c07b081e0d7204dc12b0baa167424a40839d663ae4768845d03e2105c71c840e80f73acc03d40419a9632f40b980d5001601645578a0b115e22b45588ee9156a12b445382f91ba61b9c6908ab31cc6389455b88b1050e1f442c980e900d20c9404d83e10bc60414627860f0d1a1a3c07f8387010601042cc408383da0ab42f88de70baa34642938f150b6614040ee862b013e10ac21a8067071212ec6ed851b1be6132c6f7864f086e13bc32182cd1c5a110c7238e5b044208940548ee905f20f8408280e9156212b429e847b04d6074c0ec80bb07f2020c56240bb84f60f3407584fe8153078c0c680eb1c72084c105830d1c8208e4759850b1cae2b142ab82cb03b23ae40db8ed102b611742b5409b80b2374c6a586e7197a05cc06a8c3b03ee1a6c68c85270c9612ec005842b086a2abc50588ad0b261f441928ab3156201a414388a71dd22ad46698d211cc6389430787bb0f7a176415685f11e2a16cc315806701de376c28d8de70712132c6fa8def0c9e13bc21b8643059a38b42218e471cb6088411285b31bce30ec6e98e250a2619d462786030b2e38e42048e41081a395c20782cb082e085c75d8ed108ba07c2041c5c10a120592039c0e300e101be3aa832480d70f7c1eb806280d31fbc27d405d847a1b8a02cc6e7114e398c45788b1115a016403980a90256017403487ef0c3e1ee451e8f15156a313c07f842101aa1a6c68c852715662ac46a5864b1a421fbc095861f0c321794315852b0f7207b427d8267001610ac101827904e6334c4ba8ab707ba389477483450c1610e4166806b1dd20bc455b83dd013e0c340378315103e0a942f38a050ba101be1f2838d0a161412035cc3b0a26180c2cb8ddd099613bc6f38ab305562adc18a8d0b1a96133c75989751a42389461d85130d46180c65f8597081613cc7168e47082a111c72e84490442155c0b4854b103e0a942f38a050ba101a60398ab100ba133c774817b115a22bc054812b0262016462780ff08420354005869b1a3210ac373852719a63acc45382f1156e0f746908ab31cc638945b788b100de3ba40398ab100ba05ec24488ad115e02a4095813112ea229c55b86e715662dbc458806b103e0a941508069010628f4324868c8107020c3af839c8107098c18d8315049621c42e84069956e22b445888a716de22bc37380730152017403582a1054a04ac774861f156205ec0988ab3156a182c25686c9025a04e404d80fd01060c845318069063618e2041cab700e63ba402e86e7156622b445780a9114e2ad430588b116de01ac1528ab102f612b4364812d0272207c095861f12ea02e44ce406f9876144c1968603022e0774101806f064228f45318d0b05561004202852b06d2052c55a8de7068a182c2568105087a37cc36482cd1c1213bc05d81e70636189c6a582a1197e0d5c6ee808281772ad455b824d00aa0a942d9854b00ce0442037cc3b01fe108406a869b1a32149c005842b1a42144c6698ab10c06045c0ee8203065a3ba409582f1156e0f745598e631c4a01bc3af87cd0d1901be68582ab0b121004202852b156a379c1a2843d1be60b3470484ef020a01bc6a5859680df2acc5588ee902f62ad425686c90c163acc1788ab707ba38942798e2d1c8e111c224806f0dbe2ae476282e308a238e47208e5d0442155c76780bb0ace395c1658f1500f502ee09682bb017501be5598ab11dd205ec55a84ad0d92182c0988ab7063601bc0838131156e025c09481550b9616ca083c1071dd200842d580ba820f0c0409686390a1614fc5588ab7063216cc2a580670736041a0b4ceb31c72103c72c82cb1d723b4422e81f1082e058e7278567096d044604a815e820f018c13540bb8b86019c2d9406f95623ba40bd84ad0d92182c2448975156e041c19e822b060204e407e809d0a7e0d0419f8ab70c72142c3698063158a02ec0d380070ba201bc36e4107863a281440f82a5133a04b409c80b8820b150c1fd83d281fb3ba44f289e30282019c2cd85cb050605742ac40b99dd2213425181410906019c1418ab880d704ac774861f009e2adc1788ab102f612244ba83dd15660f94502884d094627ec25a86c9156a08ac09c806b064216240a080670b9603f40ae8ab90ae214340b1812e80bb22b445780a902562abc2c58aaf0d461b9c03988ad11622dbc4578975015202e45578ab707ba152c095861f140e3ba417887d10566189c19286a10b662ac455980670ce6166c337851b022223ec14a85c3027208f402e812f046e09240ae857081fb2ac477484ad07020a0c23d84b081e723b4479868281732adc45688af155e02a409585870fa21b94074805900e62ac43738ab30d4638940988ab5068a379c62780ff0842035434d8d190a4e002c2158d210a7217940ee8203087a0b34150831b065a0a9440f8a0719a625d445388b11dd2352c08a862b147a14ac78a85491be613e427780b9155e393472788e311c2246448f80f2817338e405c84d707d2074418081390906) (q (ReplayFast.packedGroup 6 0x3a42a78b751331070e074881f132906fe0a781c3037d0a260ad806705120a0c32242d1956a0b042dc42b385662ac2135c26b155d0aee074813d07590ae655c89d112da0f6a0abcab102ae0ace2598170854f090c059429f955e15fc5038ab1037e0a9c1d7429b853e0a6a10ec6d104390a9e0e5874f155d093655a822b09661a54126428f84560afc0af428d8a4a0de2144c067096a1cac0b8428588060aac202427f950a1fb450f839684bb097455d4279847609fa13ac6cd1c9d06e626781b8838f2ac40e3855c84d7164c1d641bf956206f457181be84d3134c1be81d084bb25d412e40038712000c0a5425d94c605aa12bcec5134e3b1a126c5030259092e165823f8c2e396211bc6cd0aa508c613387bc8447031406080e90845086e55884a709f90866370887c84172aec14e832880f707dc03d42078a0e086455741fd8a462a2c55c41f18556132455941e38256168424e4059864e01620d8c1b119ca03540b98cbf197a2c2c67340df8c36037a0f0c6610371069e3528ab083470a1419b40818f9a020201ac0351561066e061826883231b24558418992e20faa0c2c56d156505e6174818882eb0bc41f2416b95760e745b7818482d3295c55d416385f605e2068c2ff01a1052e0b18e4c828715ec55d4123817e031455d8a7d05b9045e00e801903a10446011801f03a1043e3af87cd0d19041e1908a630c0a151a081c9750d9d03ce4ba85748173066c55740b38dd22ada054c96f0af5028635c8aba812b0e1c15686a68107050c1c4405394ba014a03ec4b513ed01ee275864080db2ad41478ae3067101ae55b809f071a0e4403e80ad006d002645680090a5201763f482ad0abd016655c8a2115721b6c25f899107a9010676e8f15084900ee55c83c116060ef2016c2f90bc500264ba80090ebe1f3434640099dd22ad43738ab30082182c558817b115e22b425680591162183c004827900d2118413381ed0ee20ab42ea81310b1216cc03381bb140a01aa004c60f0a2601646e986e719a62ac402084cf036200ec65f817319b6191c68c85271a422acc2f281dd0976002c21584351dd205ec45788ad156a12b445382f91cc6389455b8b6f116200240f68771055a17542c485b300ce172c6f381bb050605746f98437059a00b4284850b140a15c4054806307f2178413d8295027202e41ed402d80ce04c4774860b156212b417c802d04ce098c27d806d0cbe028c32b8639014a0c02016cab11dd205ec25681bb07021b2415584cf19a632fc0b98cdb0c8e1794685860b05f2389455b805500421824081827b1c120f841fe84ef187614c46278e391bb60ffc722835b088e38b403d40099c4a01646e986e719a62ac402084cf036200ec65f817319b6191c68c85271a422acc2f281dd0976002c2158435114e3ba46858ab7021e0f842988ddb1bea10dc16684cb09de30ec1eb895707be2dbc30788af115a0da455a84ad02f61b2428982ab0c16398c4588083156e043c1eb83df16de1b4c020860f06d21b9c5598ab11dd22ad4256817b0d9200ec17c80e900ba00b408880f30376168c0e4821b0012018c2e0839f051202cc0504083820e025403380650b66313c14e842307fe04d40ae835b037a38b4723844700f604b42b38e5b1e2a352c1108eb3036608942ab84151cae0b2c04140959dd2041c5028ab70da62ac4256817b0d92182c17c81bb0b460e040ae828d084617542c4887710ea207c091834b022e057c09480950295048e55b812d00aa0274111838f0012048a035c4ad05f22adc0358ab7062a142411f830d00aa084404b80a5073e04f4094854b022e255c43b406b80d605a429e816a82d30be455b806300d60fe416380b7069e05a20b5c487085d05a61c9854a81532ae417c8ab10a860fec2f085df052a1acc2c7407b899e342c15583e118763ba4010816d00f6352c0d9407b882a3974110822501520a7c17b8ec508a23c5475985571d9e05a40b5807a81530c6c0948097061a3acc03585570a42114c7628e391e2a3b3c054416b9c9a14ca0a5c097071d048e1d18062822f0d2c15d815e814302840af4111812e07a4105410f956e2dbc36980410c1e0da43738ab315623ba455a84ad02f61b2430588a705f222c40828111013a025c096810301e63ba445888a7156a0be40828ab1008205ec45788ad095a1b9c5598ab7020e045c55b8ee902ba055421181290b660a7c15d8067021e0e5208bc5a3037a019c0e481c50b660a7409a8129053e0a6c1ca847508ca0e7c1cc83c91589044655b86d30c1e0da45588ee902f61b241c68391103e02b45028301025a082409c83a701d217442af8999024629743f087ed02222adc369839115623ba40bd86c9071a02b4096839b02b606f40c884bc82232ae415c848312b6252c172410395623ba40bd86c9037602941ca86d9022103ce002860f1dd22ad45588ab716de22c4033806500c216cc14e81350d76040c094831f053e0bdc07983db13220e72087c0b104d9041e55884ad02620184211815d0b4503f62e0830900c60eea01dc8ad00760ab43e8868c8077041c02c8ab50dce2acc02088af115a229c5b788b115623ba40bd84ad109a162c30f814100ce06ec0e18193032a07140e48501017a282c30582f9156e1a3c01d82f901fa2ada01dc7d10d42189c26f866f0ce619d403685e712ae) (ReplayFast.packedGroup 6 0x1012122c49f011908de5578cbd09a608da003c245000d0ef61de8e2c864b336c21141cb80ce1c740e581ba85db1d7c55d42d39a420c9455941e58c6e103200bce250c41005600b801505da0792157c7ed0fc219cc3378293055e0b4c0974327940a0c9c4f842d392220b4a1a9c67b06a5071e6ed81c68813144c1b043258c6e0c92201c6370ce10f1e0ad84b300f102fe17c80be838f10040e340578fce015a02fcabb12de017a1dbcab30602147a162c48907ba0b121b8cab10e7e0dc21cfcab31a420aac32c438f884a3ae21a9c62109ee1022198c2ab09710c9669482fd8556173a165cd0b086d08fe11f82ca85b318542e242d19bba0d9215ec513073d0ac60948243057903d630780f4809b2abc0bd848900990a5e55d829d0af1039e0738ab4850b2aec456851884fb06d4201427b8c1e1f2433340d781ae14da135c095070232fa11bc64d0c6907de11e86d483b333441e341d384d218d20e3c409036b379c6f7415f82be2c7c19841af845e17e20a2c237028905565578a1504d5030e06080c30ee61a9a0a4cab5002e005417a82d0817f0bf4263409583ee191c27285b5067101e61c78ab0807b16a42d583c28017025478a8d4b0a7a150c4bf8a0b08da11ec55a8de71c7229f421c8ab119a6002c55b8e25087a1fbc0e3868f1a1600f40d883210a120d4c369842b02863acc5598d21063e1dc43db87730f6222b4453800905c60aac32585d50936398c10182d900ce0a1416682b100f23b140a5844108921144114810b058610747708ecf0aae088472d8e450cea313c1f88cdb0846344c69485cf0cf618842b1864f00c602ea01ec095087210f423d8b21029206d43e887ef169a1f9c346803d15661dcc05f8b4d0fde2adc53e80a3013a027c13d825900ce16cc32e8663035e026a05fc68d0ee600f42ea81ed017e083411e827b00ce055205fca0b01d2064c1d6858b055a204c05f41b58fde2ad41588067169a1f440aac68d007a1dcc2ea809b115a20942144149812a10e421e87ef156a2ac455b8a7d08f611b429e854312c60edc1fc87ed169a1f9c3f08ab303a6019c03087d10d1a00f40a481ed0ee606f404d8155000206d413e41d3956a2ac415887d10293282c4bf868d007a07b43b985d5051a10fc2c9826b064a03a40e981d9158a17042e48149041a124c14b443f832a064c33c8062838f2ac455a847b08da282c02d81c70562075c35b443d8abe1f443de87710c3e167414e8188887325fc2708847109a0ab410586db07c504de15d8136886f19c42e783eb085f0aac21044258596000c72b41ef989e144c0f744238c8e13c407f41098c6a13c41cf409592fe282c08489f1109a183c04a4411896a12b44fb435188220b04274403b9572129401d4347868e0d44180434d8c960b621a3c34706990e161d3852686472ad41c283230251108668f8634881b2acc69082ab1a521a2a07fc0ff0c8e13942da864c878f0fc466d84e5070232fc326437f86c218dc65f837f078e32f20c7c41f031d102670584ee880b382c28e44039c1610fa1a5c52b069510062958df487ef12ec1a541dd9a8207721f5cd410c5506c60d88d16801706c400540d581aa345a1d3c0d51a310dbe06a800a840f081c1b7439f840e10021b0c2071a2907de0fb8360851307dc21040ff81fe0d82142c2891561068e0d1828484470e7c2d240bd817a088a0f1c59d03c507860d181e086fb21241f5416f85f205ba1bcc37915610c2e1d38ab0815302a455d427984f22aca02fc05f157503ce0798aba8337036c18540bf817e066a10ec973043908c630d8230831f10ac1be818e87e303fc210431f95663484155831e86770a941c6422f867608ba185c36706150f4655887ef02ba0f421bac7e50c7908be1ba822e87df15cc00143eb85fa178c55a43e7813e151a1f2c681155d0f7e3f787b880eb2ac4259815b024e09dc03280748337031414e819a87af2abc15284890a7508fe7128415047d0f562d087e909410f4e55d860f0a1d03de2c980f687933b5c76c89df08ae3394673811704d218a45578749078f133c55843c191622aea0ccc013001a090c0cc43bd8c46379c20440b387e202ca093cab100ca12cc09343af87c20f321d5c367156d0e7e35f8549102604aa1ccc39f0732018a132c50b04ca0f7c2d343a780ca0ac2187c263061d0e8e04f830c873b1dc4148439783da186c1484395955e28542c583ac8727186c3dc428d943227fc4fd40778f920a3403b42418f520904559438f80ea05c216ccde7156a0d2c21e85fd097505be17e86ce812312d4510816f03760cbc55882d901220c121a4c349068d0e26294805c85a32ad41fe82d0819b2ad406682f907fa019404882c687032ac4668837f02490df61fa864a85b7281440982da8313211c0c4437982f615521a9c3210d0901ee03d8400837f06fc55840778f921f5c56340558642298c55b830100ee0152108ca2113f501de03b82108107020c0a5427584ea39321a7c3e104a50d2e21b8de71be50ce60fb8352866f056c15941279562056c2a2412599b6191a090c12702420494563432d8fce1efa18fcd2d1a850c7650586b48633212436743118baa17fa134c3e904d10bfe68582ab07fd00ae2bb802b0505044e029811285f71f5c1d541b999a62ac45578cbf03710b96190860507190b761f7842e85ab))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc1718e391a962ac43e8825d092a0454235821508da01a435082ad1c5a175404d81910a020d8472081cb0cbe19bc339814b04421af412c8533044a1b141a8800901f102ae1198ab5035a2ae455b81d115661b0c55d80eb050e002c35f80ab06c602fa0e8ccd3187632f419c81ad15720b8c7628e3905122ac409283a70592374c6a582051cc62aec627851306920db432583f7156a379c12e85d7156e389468581f108560b346ed83911bde0744716836104420894228849b15663484155847d0bda121c207824b02ce196c75d83771dc2089c161800b03e90dae55d876912ea0a144ba836a835b110c5588ab502922adc3e88abb0c1e111c0d68ab284672aec3b48975050a08ca223cab104ee066c36181a684671f4411982868887110c12e860f0fa22aec22387690659111e55b8ab30d46054655a860b15621484132817b05f2129c10d8151032a07240c985e70afa0afc18e85c107f201b2221cc3b1562334c6e98d4b0a2607bc6278e25156e379c30787d11cc632f412e81f11bb637bc0e88e2d093612646a5860f0fa2398c55d84471ba630ec1448125074e144c0f78c4f06fe0db43258de70bae10ac0f88ddb197a37bc0e88e2d06c20b2410283f7059a0e4411082251a163b1c55a8e391566348415581090bda121c207824b02ce196c75d84428937183c3e88447157512666e98d4b051204941d3837f06da192c6f385d708560d84164820507ee0b341c88221044a342c65e8ab51c722acc69082ab021217b4243840f0496059c75d8409157629f44b782e308d6125410b846d0baa026c27d800908e619bc33989b711f1111e3b4832c83bf2dd40ef42f786c60bda1c7ce41071d10ae0e386210596008c0718268871f0e441b08449044217cc22d838f088d1076125840f0cb6059c22b41af9c823acc20a841d035e14ca20fce2d06c23904110822506a210ac0d7824a860f04e4183441d86c2390420f43518cb6085a16cc5f90222131432740e59c4a376c0e38def072203941a842479562049c0328ec5037611440e48229021604dc20e8ee10cb614cc7208e2d0c86091c16c4495915a062220fc221083d0eee31083ba882b3acc71783611c82088420f8e2504950f8e42689f081230ff4048424b882a092a1b5c7d107c61a9a1b0c36b06c10e4671c835285c318e41c8869907190b6e03384a0858f14a402e8847042104761088529108e017207bc2e1098e189408a40ed80ca09dc1fe8ab905f205ec2568265058e0334355831d0c72027404886ad0d6102fe4ba87d1142a164c05f83fd0c1e177c3dd80c301ee194416d82ad0baa03b408e4487997a2abc6e9840b0bf20444269864e8903019c26142338d7e14ba01fc639007e08ca23ecc3b189e07bc08442159a16190c16c802301c60852058c0b1071511b63b988af06f507c661d851303e111ae3b887ba814f2acc053812c886f1f9c31e43e9944a09d2147cab5051e04b2179c7690fce1ee20c5cc3b05120254092818b197d0856134839e840f286434f41f19a1632f404a8d13155e081c10a85cf05e6342c21b85cf03e20fa221ec439087909063b487e70f7106be6e98de7156a393472785670742247c0d741d18c860b6401180e304d20d5a0b3cdd31bce2ad468584171c9a393c2b383a1123e0744332824102cd0776685867103b911960f6811488bb0354164438387fa0e0c167407b987601ea222cc3b189e11120f7cc3b03dd06be0e88665035d116633f827d068a13d2217c2ab1a96173a03dcc4f0a2601ea0eec68b085e077222bcebb0885093e127824880833b8402044458a2606ca221cec708b63b2c77182c30216180409b442d8ed219b20d5c96f03550af655982ab1a42342c61d82bd0bd910ae2998eb3083f3ae420483ef08560e3e77082e3071d085e10b844487df0f1c22d82e31d8d090612083ee84d70a2413544199dc23ae4765804087db3b2c0858ee3083d01061e3804086bb0d7475c8ecb1dc60b0c0858137044e3b7420c867d02d90eee22186430892114471682290ab610b20d4c1a9077503962248e2d08a2190c114843901ca042c04183ec885b042c110842c888f08a42234453826e042a092c12501291136774841c871f3b1c55c8ee11dc63b5c76c84d11d9611641c743519c720d42222c2290889111e20f810a824b13c4092442b845210aa216c5f308590fb61f6813683eb04dc0fa436f9d720dba1a8c3531c8211241a88451044208a42f98445821610b6770841e885707d420fc41d026d106620c8ede842f085c2294409842e3b421e3c55708a50dbe2ab8ed086c3391c72e43539c8a11121a8ce451cb90bbe1b7842c85930dbc21542c5883e10aa114cf1504510b0e78a82c8826f3c54161407792da01da062c1e7026d016606280c100b1035e17782c48027004c06b434981fe102219bc33715610d1e1e38ab0863b0d241a3426186a22ae2103c261040d0996243826484e70d4c55a4261812a0d8208fc31d155d001e0e2826104e6047c00340578fde015a21fc04f09120d6619e835887c70f8c1e887c0814f029c2ed443d81ca020a0e9c1d30bd91096025802a87d3134c1f48424880b25dc17041b5836a1012120cd37048234d2011c0230042039a072c0c7019216ea071c0e301ca16ea21cc0190036039a12ecabb0ebe0972212c5c703a1108e6e985c506ca) (ReplayFast.packedGroup 6 0x376c06a831f0c961004627851303de04242f6842306b6183c22e820507ee09f4731803503da045455b8aaf197e0e443348e2f06c208841128abb03da389455982ab1a16374c6908669049602440048eb300b102466698abb0356024206ecabb03be0dea01ac25d157600d44ba8319157600d44ba8a0507c603740818847055a183c14840eb844203aa06ec0dd156903ae1128eb300b1037655d80dd006a25d450283e3050a15a2072caaf0d7e0a1a06ec60f1ba630ec1448d0b08ba03545588cd3024a0fd421a8d13081a0fdc55d803512ea037471282cd156e34846948ab30556398c50283e31a9604542e78aaf197e376c0e384cf06720e441cf835b1c5a0d84110822501ca092c22280751572082c6f3821d06d217e418a864e81cb3ba4759805881bb00d455d8ab71ba630ec1448d0b08ba03545588cd3024a0fd421a8d13081a0fdc6908d2915660aac7318975140a0f8c3b98771055a175414e81890c0e379c55c8aaf197e175c6a584cf00ea0ce417e839f189e11146ed845908460d6c2898e2f07220d8411082250122389206dc299157500d601a8299157502ae307811480d3297450882fa80bf281410840599d72102410b83ef05c608a476383ec807f10dc55d4035806a00fc1ba8aba807f097401a803f15762ae453e896f140a084424a846d109a175415680590bf500fe55a8ab7006a2aec01f88ad071100fe0348aaf006a00fc5598abb03360ff4252817d0712000442380aa807f2ad401a803f017e2aea01fce25156e01a461d8cbf012a342c6898d211a522acc2178dd31bb6313c01f8e2d06b6352c15e403f9ba600d46908c3b00d232fc04a8d0b1a2634a45598aaf0bba10bc6ed8289070a103420083a7059210d41fb827d007e33446908c3b197e02546858d131a522acc2178dd305120e1420681c706c2376c20083a7059210d41fb827d1c720d4c7318221044a352c6f38513197e30ec6278ab30556342c6908dd3057a024416c8444807f374c6ed840100be3b1c2678d0b1576352c4ba8a05073e1714211803f1c5a389205fc96f140a0b1a02fcabb12de281408e403f95761fa43078eb31c72398c1c78529001201744098847043216f421489fb02321cac51284c30226128201acabb006a1da430787e70f7100d655b8ab51ba601a45578ab1099e30ec65f809519a60ce401f8d4b05a6376c14483a70c6e0db43258401059210d41fb827d1a422acc29e854302f638e47318abb095a182c05f827700ca049c0c880351572052c02f82e312de11046858e25073e18d40e38365011e088411282470012050c19080ec817f09746e98069155e2ac42678c3b197e025466983391a960b4c6ed8289074e18dc1b6864b08020b2421a83f704fa38e46908ab3189e144c1af842306a617147318d0b055606cc71783610442089405f82e31c4a103c1258eb31d7210240208167083502fe6e98069155e2ac42678c3b197e025466983391a960b4c6ed8289074e18dc1b6864b080234845598c4f0a260d7c21185c51a160aac0d98e2f06c20b2421a83f704fa38e41a98e630442089471280919d8e38e420e403f8c1e2ad455b8069155e2aec55889751ba630ec1448cbf012a0e9c16484cf19a60ce431b836d086a05ec731803f0f9a07741fb80bf00ca00d46a582cb1bb61004759827d0122036c55c82e31d8a38e455d80a100120392048cab105f20ff416780dd157605ec032803512ea12b45028ab3024e1b0c13b8ab904860de435585df02ba15c41ec83db13a2024205fcc3b00d232fc6698aaf1562133c289803f0f9a2aec4ba8e63017e2aec7598dd31a16313c0f08ddb051202541d383390c6e0db40ee8401059210d41fb827d1c7215e46a580091c4a0d5c0e385c5072238b422481ae81cb379c07240db85f20ff416780dd01b615dc2488149070502fe7598dd31876334c55884cf0a261f346858c4f03c2376c1448095074e0ce431b836d03ba1004164843507ee09f43eb87c904ce38e455d8ab31a42182c18a8d4b05560bfc0a584450b8a108c2208e2f011e11247208221082a14cc0048eb908120fbc05f8ec705c609fc0a180411bce296c712844b043d02fe71c835d081e389201fc565157600fc55c8a7d00d22abc55882f912ea12b45028ab3017e0ff403286ab0d8609dc1bc838302ba0d8c2b883d907b6177c4e88090817f374c61d828900d232fc04a83a705922abc55884cf19a60ce431b836d086a07941fb8d21156600fc55c8ec5157625d47318c4f0a26068c6ed840104fa352c1af85c508460e4455d87bd0fc21fb46a5851314fa0b8c71c8c3b04ba11ac24a8d0b08da04ac71285d50b1216cc20f828d0cbe19bc33980090ca223fc090814281230ff417c817b012227ac183854c807f01a455787bd0fce2ac40bd8abb0f7a1fbc559828300c2019c10d81c9038a148417c825d0b661eec132817d055a090c000818d034e2b142e085150a1200fa055c429052a0c8a034c029015601a405f8ab5156212b4032836a817f2acc55a8ab104ee05ec305830b156e06540c980cd04ba17ba034c7d11576183c0348769065901a655a8cd303de2ac461d8289024a352c05584cf05a60e9c2898c4f06fe0db43258dd31bb61004164820507ee09f4559817b035a2ae47628e63095a182c71281c70722379c6f78ab30c1e334c0f78abb14fa)) (q (ReplayFast.packedGroup 6 0x32c76341778d2e0cf413440ad8b6202b4172416794b62aea0afcabb03e602a414082bf1571055e2ea81558952078a02cc0590259028655d8a810141041e55d81070151054630782f2829f25bc369410b8c9a165465f40db84ce1f0205ac65b08b602d406d810a82932ae425384130a69009e1818183004d043e0ea81488147379c2898d4b019e342c0048c3b014601e2067c10f157501ce0678072826f379c139411b8686046a093c633023b04742fe862c81b704dc09380da8293073c09641459566014c004815b08621092071caaf0b1a0eca05fc5d500bd028e05f8cd2804718b401180e30146074a0a1cec50249049e75984cc824b196c75982e30831048609585d50945042620182fd08420faa051c0230872095203bc3610211014e502800912da2aec1f18069006a183c53e849504fe00fc15680c7064e05ac2db86d31432219c42e886514b6014c32880770caa1f244ad80a30289031e50289f680e7031c039411f9a422acc15582ee8237023c22482210235032e75982e3078e0dbc065411d85a20ef208dc5f3078e032e05a80cb08a504666f384d482133894316410383c208bc6ee81968027090455d400d801a004a07bc289024a09aa075c1d907e20c9206dcee30899032e770844c818b3ae420d40c39bba100205acee90451024633f835280f70b341a9407988162ad203ac103156d017e4b6805e80df11f403d403f88da2aea00ac15f15690046008801480132adc004803f157610141c4403f9576002401a83dd15722ac401f8ab502920b9c0378ab100ca2aec4ba807515662a043b486d70b6e18bc0bb851702ad01be55780c300dd00fe55a851319a607bc627825d1a162ac461d8289024a344c06a83f500123ba422e8035068a02445578cbf0372133c0ee82030696352c01f822f156634846ee82ab080209f40cb8643036a0e446f3840b1c5e0d8403c8e6301d6092c71240918c1e2aec004897501ed01be07283108013002455a4039955e1634037400980722abc0148008807300240488ab3006a2ae4055817d016a066c01c40b58012024412e8c3b0512342c06a831f016a09ac689840d08ba080c5598029197e3484694842f06961fa43078c4f0196031404186291a960af46ee840104fa036c7318eb31bba3b1c2798e39036a11040478221044a17cc0208ecb1d7214cc7208e2d1c4900e624b8038818b313c004809104ba30ec1448d0b01aa0c7c05a826b1a26103422e820319a22aec5598029197e3484694842f06961fa4307851305563b1c08b83ff1d6601a46ee840104fa03143b9877101b6398c6f384f31c7206d41c884491a961ef420587c91c5e38941b0840f0496088432d8975140a175422b89fb0b7a0fa420b40c58012183c14840b5806a097400480910052013455c80ab15662abc0bd817d0072183c3f480cb0c52020c61d82891a16035418f8d4b0c960aac6908cbf012a344c69485cf189e0af46ee8401031e0d2c13e8ec701b6398c75986151c7206d4220808f089208842f980411d963ae42998e411c5a389201cc19b0071001600285db076e17dc08d4091885a2aea004c25d1a162ac461d828919a6049468980d507ea2aec75981090ed2103422e82031a4234a455982ab006a2ae40558447012219ac1a58119155e389416687d103da25d43518009016a0bac11d84c1064203140748154818b2ac4247820d012e069a05ac25d15623acc08481ed15761da46858c3b0512334c0928d1301aa0fd42068ab3055600d455c80ab088e34840488d290cd60464557845d04060d2c71282cd094a056c3e886a3023e00244ba80c50302060c08e83210169031612e8ab11d6604240f68abb0ed2342c61d828919a6049468980d507ea103455982ab006a2ae405584471a420244694866b02322abc22e82030696389416684a502b61f44351811f0012281c4ba82b300c202d4190811d0826164c062411d95622acc0ad80ab07ba069c12180970676029a05acab91566056c25283dd157607cc26083b7057e0a941df83c3082602d408e40099576389476388a70012398c6f382731c720e3c71684f31a9617b208fcab100b606dc0eb811e823b090c2a541199d6609746858ab118760a2466981251a2603541fa8abb02121da42068d211a522acc1558035157202ac22380910cd607bc6a584cf073e3774200845d04060d2c13e83450a26313c08c8cbf032e190c0da83911c4a38b41b082010c1601e42898c4f04ba342c7638c3b1cc6088471c85f31c82116c1ae840f1bce102a08cc769156607b435181508213046412e8abb006a25d40b5803f15662ae4055860f02fa0f74305810907be069a08ccaaf0c1e0452089c0b50715042619083ab0207025c0f482e081f32aec456897b02d103b6259828081570a8417b405980b6170a01ac03500b21f340f6868c8123334c558851308f9016602c807985322aea02cc03f00b200d40f687e90abd016655a805918760a24685845d1ba6352c10280d5063e192c1fb8ab3055634845588cd3024a344c69485cf1bb6100413e803503ce07a473181ed05ea2ac40328277157625d45028e2501560d1c55c8ec505c629f41948de7001237bc2af841107a201e435582b9029e193c0018090815702ac55740919d660eea02ccdd31a962acc1558d211a162ac461d828919a604946898d290b9e) (q (ReplayFast.packedGroup 6 0x4c55980b9156a00d40048ab7040238e471280950556144c6698d0b1a420ba4008806f0cd6352c2f681271c820d1412582c5063e1a2c101834b0cf6005c0158e63044208940028ec50a660492018c05301722ac40bd80131566393472785670106052c48c83a1060a03240c881bb0fde1202015c0cf0496004c18f809515660aac34585130172334c6858d21156e00d40298ab505d20804008806f0cd638941398361024e352c2f6400f9c4a033c0098ab3055602542e78d0b187602e46698339073e049c690851300f208fc1008e62800b2ad405c8ab100262acc0ad8053094e002455b80cf006a0ba430782010a4202ac007802b04aa1a8c002803103060604234869304860b7404b804b008a063418684270876061405a82b503522b12018c00900a602e45588013156600ac351860f03c206dc12d803f02b6129c0b880670476026a002c201006a2adc02980b9156202ac0098ab300561a8c0398a0704aa1f441ee82e90022183c0ad84a7033208b42c28693034e0f040b881bd006214b40028067007203a414f807080e700d402982e9156e02e45588013156605ec0bc817d028a06640d3402b801e00d455b80cf04020d14685824b058a004c18f809515660aac3458203187602e466980f70a2601f41a58d4b1a42014c174801100de17b406180171c4a04dc71c8c4f1cc62ac41238aaf197e013424484cf0626040c759814b023a01dc2248e41044214cc1b78041018a105c20780a31575003e3078267001e1fbc3de400f84ce00d455b805301722ac405583dd04020ba4008860f00262acc0ad84a700e600d455b805301722ac405582e9040200440098ab302b6129c007805300262acc05c8ab1006a002455b83dd02b607a404b83670096011421d8279049208f40ff838d054a0162007c693034e00ac0de800f02fa11fc04280df090a09bc0704073833208b42c28693034e0f040b881bd006205f40f3852d000a019c55780e900e6281c14f80e3025d008e6858023024d004605c80131566014c01a86c300220e0a05cc7e90c1e00242af8227037202fa034c0691575015602a8aba816725d455d40138c1e004a04ac0cf1a1630ec1448095197e02cc1e98d20816703042574095817a033c6858c3b012a12bc05c8ab119a6133c05940c183160e0205ec0cf1a1630ec65e8095095e0f4c69040b99a420a2c3364047940e0aea021c043008e00d203bce3900ed01f66858ab31a420aac03e407780ee10f404740b59566119412740b38672100a00bce39002d024604c8258802b04ac55a809b0b16019c43c84db0029005e0488016806f00dc73140a19c4a38e403d408995663484198407d895e09f2035c1e50f720a4455987ef066d00be0178aaf00d61f44346406b845e06b40dc85d480bb079c13540038c9e000c138402f805e211c120402f940a06d41f18197005e1f44346402f956a2adc029826301e628140da83e3016a013c05083e1032e05ac172805d15620c5c04f83210166097405c82350112127c095856901f602f403e855f156605743f7802f00d502d66a58dd300a62adc05081f506fa313c1f881d1023e081455982ab140a06d41f18847032e379c55a82011cc60f840798e2504ba05ac685832105ca03542d7881f063e04fc09e821f0c960fdc2eb8089025602f408680031c7202d2044c197018204cc01f8333041604a45588ab90112021c07640b59d660d0c224813f140a06d41f181970256031c05e8257021a193c310808f023608841e480b50a66390431684d50212334c3928cd083a328140da83e303ea211c2b4406b84c60c6c035832102d503ce0da813101e6014c0b18ab481e72ac4367884700b9028605081ad0372175412040a1956e0a040508ab3078203cc02981d102c62ad2140cab10fd2157a0e8c3630782014c121831b03a20f9a050c3c1014109f66a585ce84d70a9c18d419d955e098c09e819c84b308f41044059956a0ba402c4145828a2ac2114c245045102b630280ac829f053c55d41d18b5a2aea0bfc30302fd048e0e88122823b047455a4127824e2ad212ac60f08c9063e1fa818f069909461b1831a8497033c6858c3b05120352123c2e3001106560ca8aba8217042c55d410982122aea0d1c1a3157503be0778aba848b2a0455d42418bfe2aea076c0ed157500160028aba8477125455d4233886e2aea117c607157508a61db8aba8017002c55d4227873a2aea10fc2d5157502f605e8aba843b11cc55d40bb81762aea10dc5f51575085e2888aba80bb017455d421584a22aea108c6311575080614c8aba83eb17fc55d41f388662aea0f8c429157507be28f8aba83cb143c55d41e389f62aea0f0c3871575077e16b8aba83bb0a7455d41d985262aea0e9c8ad157507464c38aba839f2dbc55d41cb915e2aea0e4ca3d1575071e51d8aba83731dcc55d41b792de2aea0dac975157506ce52e8aba835f298c55d41ad8ee22aea0cac3330ee6078a0a8c2450251042e04f8151032a2aca084c0eb1a96173c08484af021634820d5cab10d8609dc0d341a38ed21f943dc419b957209840d34197855a2aea0cac263027e144423b85ae82ff05fc06c84e283271a4407d402781b2009a0c4c0870a95050e1f080d90086098c04f8686806f0a6455d401f8032007c010803681432aec4ba80a08197050c55c40b5816a) (ReplayFast.packedGroup 6 0xdc5578157025606ec2c581d7076900ce0028321005e2adc04f83e1095a0be415f80ad0486018405280b104d900b601b80e903da2abc5038301025a004c09c87d1032e204c0f8821f104203c2015c0371572056c0038aaf140e06d401784ad03fa00ac016803303ce123c0c08413029203a41df8551052a0534114805700de1754246859d02420f7c27381c7133500ce0028037005607f455c815b005e001c5578ab7013e0f84256802904aa1a8c114819b06ce00f2016c00701c900ae00380e5000e2abc3518201000a00dc55c815b005e07f4130805b005a00ac013831b0a42001c5578ab7095a0be40f7804d157206d40a48407052a00ca026c49f0cee0dcc29e847b07f207040ea85c08097187c1114033891a055a015c02f026606e430e802a805b00bc423884d0baa16740cb813300571a4c0354007956e00bc0598037005a05ac307802b040200dc002825d0c1e0f84016816b02c60c842d7813d04860b9440f809f0b6202b417c8105027e06cc0b3826502f600cc1318291022a182c096813900ea001c1cd8ac50612018c50281470772087c13f827b00a2120c249818710e500ae01582910c1500ae1008005006e2ae41f0825d02c60c842d7813d04860b9440f809f0b6202b417c8105027e099413182e1005604b418d857700ea001c1cd8087140a00ec562844f043d00b6002802d095a0be41f081ad009600041b18197009a0014000859d0fd20f5431f81e2809b01341fc85b30b02160c05b8188809b080401b800505f20f840258363020a0974132826303da0e8c0318001032e05ec25681bb00ce16ca025c201000a00dc12e826302c607b41d181ad037209940bd84ad05f20f840268201000a00dc12e81630092098c0f683a3013e085c1458265095a0be41f081d30096090c094849f04a60414057808d07f204b403180ad015203e40af8ab903fa118c0ad81a1039a2b12026c59d032e01340278005006e080412e81630092098c0f683a304ca12b417c809f07c204f402585ef0afa0f0408285ab0b520c7403c83f900d901e601b823901f9013e1218105015e16241fc80630376019c2ea8140809b00140cb81ad0b3a00b41ea863f043501261008037000a07b401682f9013e0f84131860b0092013400081d30096090c094849f015e024c0c9860f12c60ada026c005035a16740cb83d50c7e086a019c037000a0f840b1803306360a840f3824305ca07b40da816a806700dc002825d013e0c3c019802f000a00dc100825d04c60e8c13283e105f2058c115833f0682001c1e78ac5027a090c0824033800a00dc027816304c601340178005006e097404f830f000a00dc1f082f9009e12241ac825d0166098c0ba881f006604b4014860a809b00bc0bd80d702ea067402683d704860542003c005000e00da03ac005006e2adc04f83e10a7e0944186407383ca187c14b40718156374c08c4053806e0fe44b18ab1095a0a5419581d903760e940878470801f09746278cbd01fe352c685808907e20e9c1fa864b001d00b60028201006e0344016836706c60f0418d805280df06e40ed4065956e00bc02ec201000a0be41f080d3005a0f041b1836700ba07b40298aaf00ca080401b8005155e00b41b18367005206aa032c00b157101761008005006e00b41e0836306ce0ca455c81ab0fd2157a029c0050796012e01b800502fa041c55c4047834a00da022c2011cc5010e21f8dd2807317cc2e68040806f2acc1194035800a1b1c1808101075900ce002809f047a054c00f403184ce1ef200bc005048a07cc2c886d307c9004e002820f02ca099c1ca4011800a027c16f83f30411003e09b8e248013056c35185870fa2029c0084005800a003c557800b001100462bb8129008e122a007ceb31c4a2adc05c8ab1019e342c12582c500260c7c04a8ab305561a2c1018d2100a600d461d8037099e00440f681e703d2352c30785cf022a0d2c65f86890bda04dc0508449156a379c00b8127189e0d84007822108c2032c05581a6802f014c002800904b600440f68543006a2adc1ee853d036e16dc3078013156604540a781e701722ac40bd84890c2209dc032830b00ba15041bc809d03f207ec1cc8032802302e4558805302f600d40028ab700262acc17880170642142428580110a862ad425680311562019c0dd81c500c614141fc8580806316cc008402b956e0d9c03a4017800a2adc0098ab3019e07dc685824b058a0c7c04a82ab0d16080c6a585cf069600d402982f1091200dc7598e250172334c5588d210a262ad46f3860b04e6028422483dd002e004c55980b91562014c55a860f02f600d404081bf0fde1ef200bc14b025a0a941ac80cd008638e4037808f0bda08840938e410a66032c23a824d02fa0ac41d88074802300240db825b01f2065c0b540059bce033c685824b058a004c18f809515660aac34582030a2602e46698d2100122adc01a8053156a0ba4100801100de19ac1a58e391562398c30784ad068a00147628e250cf6005c0158221044a352c2f681271c8200e430580310a66049201ccd4b156a00d40048ab7019e08041a28d0b04960b14009831f012a2acc155868b0406144c05c8cd31a42014c174801100de19ac1a5867b002e00ac7318221044a313c0028ec5155e32f401c8e4d1c9e24641d08269001e049201cc0cf00a6)))) (q (q (ReplayFast.packedGroup 5 0x87c2d2881f10320b9426c824300122aba006c00b072e08c42be400b800a080402e83e1036a0004558816f0fd20dcc1e6800907822abc03781df09b20554410848c800f2adc0008ab1036a000c00381ad0015001e12d80070521002e0008ab100be02fc42381b906650026307800502fe050c16d400782461a340028267013e1ed42ce814f042a03a4023400385da06bc0b54001808a001c5578a07036a00bc7598cbd00ca313c07f8e25156e352c2568e3904ba342c0b980d51bce063c000825b047609fc01f8003000e0392001c0730baa16740ab812b01360024044820708de003c669813100ce006c08b80a10c9a0e7c2248633024e01dc7208221001601140038aaf1c4a38e4299800304ea1f4c05d400b8196005400e82428013080401b8045000a00bc17c8007155e2adc000800b001a06d412d803f047609746858cbd02e603540328c4f01fe352c0c78de71d6638942568e39055601cc2ea859d02ae04ac04d8d2101120874103812119a6003c098858b00ce020c32680a1011e11241108009006e06d4017825b000e2abc5038ab705f209744db89a70aee006417b83630536207c1808549043e0c840084019800a00dc0178577000e2abc50381b504ba2adc04f83e106361a4c245806b01d2087c4cd881f064207241c5803502c20a8a004c0cb0a66390409380230bda0e7c26a82371ba601a43508009104605da004c2af15750006022803704ba342c0038cbd02e603540178065189e03fc6a5818f1bce2abc7598e25156e12b417c8e3915723b1c00083c10396074c00c8009000e0392004c1dd00e617542ce8157013604c42518d210112334c00780670c52020c32680a1011e112411085f3008213342998e41024e008c1cf84d500e204446e9831b051e00840044019800e2abc50380e5002b08040028007005e12b402d801d003600645578ab705f217540ab802708f60d3c05582f70582207c00a4027806e1a8c141401d806e04d40f3848f030203a401e4001805e2ae400381b500560dec01f816903da06b4000801d091e03a4143401d8402001401b802f004e007400c85d5000e2abc50381b5156e027c1f082f9048616c4172881f005a0a54160848d093e04a41a780af02ae024c29e847b0bee014a016c05b003a006c00c85d5005e0be402c826d06aa0862000c037000a08040da802f04ba001c557802b02d20c841bd81ad007e17540f68ab9140e2adc04f82f90002001401b81ed157209740178007156e027c1f084ad091e104c09d802d057e022c089803a800300cc1808165041a004c01a802d032e014403f800103e2127c14a803b08ea11e41e28536807b) (ReplayFast.packedGroup 4 0x2ac43f4800f006e001411e8099004206d419086c7003e004c06d81970392211c246400f82d606e40d685d5001e14a40cb400f83a61232006c00115621fa40f6855e8017001401b800b004206d4001800715720004558816f0fd22814006815900220e5c11886c1093e003c27f805503861372006c0050016001c55c84e90d8211d4209800c802300dc00283fb07f206d400180071572000455887e9001a11d429e83a9076200ec00a8a0507fa258c0da800115621fa400889e109ce277c2cf80f4802b00540f680db02d60c840484015806e001411e8099036a084c1e78015000a00dc19080ad0d51005612f80db00622abc22a81b90095004600280e9043e169440f82e4801b0804002800107fa2ac43f48ab70cee00240148aae801700141008007157206d40b7800d002200dc1008005000e2ae42528001156206d40b7832f00ce0cd409c87e902ba05640f582a913d6003c0058ab6802313a436082cf156d003e00280d904862ada006c037036a001c55c84a500022ac40b787e908ea119c23d84e9007605740ac81eb065e00dc0008ab10fd2019c15489e313d606d4001823d02720034100800500022ac43f48067036a05bc1b8856f0e92067c0128ab700ba0dcc30d84a0801b139c55b800d000a06d455b805d07c2000455887e901d2)) (q (ReplayFast.packedGroup 3 0x352c0da80031a16000466881b1001a313c07583f50c96063c6f3800b02da001c7638eb304e601ec2248015000a2adc1f08e25001e379c00581b502de039c096862d0086135200ac08f1c82088401c4013806e06d400180011562068c1458285002e1672008c037000a06d4001809f04c6042c10b813f039e03bc2d7400f80022ac40148aae801b017455b400b80022ac40098037000a06d404c823d001a002c0fe8007157200fc0008ab102fa003c1008005001a002c0fe800115621fa40d6845f072600441d78ab6801f175400781950c92086a009c029155d003e0e980f901ba0c84108400d801a0a540da80030002) (q (ReplayFast.packedGroup 1 0x2ac400187e9005e019430787b900522abc0048048800700bc0da80031a1600046a58cd1001a313c0758ab70026022471c8045001e2adc008814b1c4a) (ReplayFast.packedGroup 0 0x55a8ab70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008200090600008000400a000000000040010084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008200090600008000400a000000000040010084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008200090600008000400a000000000040010084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 100, 114, 157, 159, 170, 187, 205, 206, 212, 215, 229, 235, 250] 0x40008200090600008000400a000000000040010084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j9.mp hpred)
