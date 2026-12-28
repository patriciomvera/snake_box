import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3ac568ab)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b435863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63b47586b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xc758723e)) (leaf 0x1121bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x19224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb6d66234)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd65a5348)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de344678c7)) (.fork (leaf 0xce19431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x10b139) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc6d8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3282d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xced96242)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e234467891)) (.fork (leaf 0xd219c32849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c460881)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdd5b324a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10aa13) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10e1f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1a233c668cb)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ec3584b) (leaf 0x130830))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12222408809)) (.fork (leaf 0x1101a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4c821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbbd702de)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c436851) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c4568a9) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12581a)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1a432845) (leaf 0x12a824))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa3144a855)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd2d9e33a)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea39452865)) (.fork (leaf 0x13e2444788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc357f2fc)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b23544c859)) (.fork (leaf 0x10c177) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe05b924c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6588b)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10714b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11620c05803)) (.fork (leaf 0x1131a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba15422815) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c23827) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1161b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba15426845)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd85a9248)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3446784f)) (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x112a23)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21c434867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x87)) (.fork (leaf 0x10e1a1) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11e80c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1e638c698b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x143856))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842f821) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43a83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b435865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a228448889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121892)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c2344678c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2444688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822c456831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdc5b124a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xb4d62234)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd4da2246)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10413f) (leaf 0x6b056)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13e23c4580f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x11f80e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43b839) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee35c5b897)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12781e)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(filled h 42 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2781f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b43584b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x11518f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19226444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb7d68236)) (leaf 0x10e1b9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124898)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c6384f)) (.fork (leaf 0xd619431843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3783f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc728e3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b23544a855)) (.fork (leaf 0xe21b43284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122814)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a433865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x85)) (.fork (leaf 0x1c22844e821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13e2744d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12689c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842f859) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1111f5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de3ac678cb)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x15222414809)) (.fork (leaf 0x1131a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224446889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844f891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbcd722e2)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c428831) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b454831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdbdb024a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6588f)) (.fork (leaf 0xda19422825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11a804)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x107607262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x123896)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6704e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc4581300)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b869) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc4f897)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x10615f) (leaf 0x128820))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1da394668c5)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x14620c11803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xce18c23827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb9d6c236)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1de1bc2782f) (leaf 0x133836))) (.fork (.fork (leaf 0x101147) (leaf 0xea1942a845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1161ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd95ab248)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de3446784f)) (.fork (leaf 0x1ca19431845) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043c841) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea35462895)) (.fork (leaf 0xda1942682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x140850))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd1d9c244)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c234466891)) (.fork (leaf 0x1d21e434867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4f01e)) (.fork (leaf 0x16629451883) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744680d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x105177) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021842c821) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b435865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xcdd94242)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a433865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d88a)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1b22644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdcdb224a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de33c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb5d64234)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b235c698c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x107145) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd5da4246)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x103153) (leaf 0xc658523e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da394568a5)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe25bd24e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c658c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1722dc5a8b3)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x11218f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11b806)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1bc3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x124818)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6388f)) (.fork (leaf 0xce19431823) (leaf 0x129822))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a452889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcf597242)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234467851)) (.fork (leaf 0xd219c32829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc05792f0)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b859)) (.fork (leaf 0xea1942a835) (leaf 0x134838))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12681c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10c15f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x10f1f5)) (.fork (leaf 0x17a2844e88d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1da3ac668cb)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1111a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc778df)) (.fork (leaf 0x1822844f891) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19626c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbc5712e0)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c434831) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdb5af24a)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1a432825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10a16d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a25449815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x123816)) (leaf 0x19a31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e234466851)) (.fork (leaf 0xe21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x6604c)) (.fork (leaf 0x1c629c51883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2444788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc3d802fe)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc598a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe05b9370)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c6584b)) (.fork (leaf 0x10415f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ba354668c5)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec35863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x1822844f89d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c6785f)) (.fork (leaf 0x13623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb956b236)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de3446788f)) (.fork (leaf 0xd619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043c861) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43282d) (leaf 0x105603262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1541a815)) (.fork (leaf 0x1762b4558a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd159b244)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233464851)) (.fork (leaf 0xf21a433849) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x15a2744680d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11e88c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23646b859)) (.fork (leaf 0x104177) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdf5b736c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021842c851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f43685d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21b43584d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcd593242)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2444688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11d80a)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722644a889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b1360)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de33c6388f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x112a23) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xb5563234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x102145) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b45588d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd55a3246)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x79072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x101153) (leaf 0x11f88e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14227c4e89b)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12789e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x11718f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc8589310)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1a433847) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14227c4e899) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb8569236)) (leaf 0x1141b9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde19c2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd7da8248)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xd619431823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63cc758e3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b43282d) (leaf 0x131832))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba1540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2644a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21a433849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc157b2f4)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63cc698b3)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdedb624c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1141f5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43d83d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x19222424809)) (.fork (leaf 0x1161a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x16228448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121812)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a233c66851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x13a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbd5732e4)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822c456891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdbdb035e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ca19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e27c4b81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c237c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb4561234)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xd45a1246)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x6a054)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc4d82302)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be35c4f897)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x10815f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be35c678c7)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x18620c21803)) (.fork (leaf 0x10d1a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1a233c668c9)) (.fork (leaf 0xee19c23827) (leaf 0x12c828))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15623c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba56d236)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x108a0f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x107147) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd9dac248)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0xea1b434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea35462855)) (.fork (leaf 0x1da1b43284d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd259d338)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c234466851)) (.fork (leaf 0x1d21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x5702e)) (.fork (leaf 0x1c629451883) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f23c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235464859)) (.fork (leaf 0x106a0b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762dc59893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdfdb836e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c658c7)) (.fork (leaf 0xd619c32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235462855)) (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13625449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xce595242)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c234467851)) (.fork (leaf 0xf21a433865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbf57723a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd219c32863)) (.fork (leaf 0x1e22c456831) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1722844c889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdcdb2362)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e31c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc758db)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb6565234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x109145) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd5da4346)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3182b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc6d8623e)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x17a2ec568ab)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe2dbe24e)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 6 4 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x214c543433f8c462bec310433d9256245c1e3413194e604c417b81d502ce204219dca19143e2a1a19cc43f159a110219bc16703a90cd653c88cf163e232218aca6b0ed60c52199c8950dea17bc2d2432d912606da191c7ef13450c7e3788a7a863b29c42e98a78863709ac12443198ed61ac418943178f5e204a18aca6b122e17d431143138ad226e4362431194ea075417b87c510950c2621d844300f611840dc4163918e058c466430794e2288c38d430183da19ec356867485ff06fc53742fd946e280c4e08a5085f72824506838c85f329ac053825301c50bde42a884f03a90bae539856710aa205a174c62714d50b9646b82e485cf243c4838a8685cb236c0ea42e38c5629aa170c10b021a06e216fca71144629e216ec84914e90b6e1ba837303690a36177828c85b33b8c7794287850e351216bc2871a850b561438d4085a70a1c69f42d1850e34f2110c22118b50b3e1108c58859b088462b42cb84423152164c22118a509be1378c4c858f09bc62542c584de3122160c26f188d0afe1378c4484f309e461742bd84f230b215dc27918550ae613c8c28856b09e4613429d8016307a13ec27d17990a6e13e8bca853309f45e4429784fa2f1a127c24f175909d613a8b9c852b09d45cd427784ee2e3a117c277171908965bf8225045e2dc2149c22516d90a46534868c851f2994342428d87ae0f12145c6530caa2a1a143cd39000234ea142c1bb14dd0a0e4b38969036d0a0651f899e806729cc1948033066109fe5d28ba7015509e661181ed184909be6208c4302af055c537426198622ad4619423398ba317c115c18914dd088662781f318a1087e6078c0d17c62abc5f2400b97a2002c13d827d1812087c5de8bcd17ba002c13e824f1812087c6058bf117e62f8c5f28bd9179609fc5dd421f97f62ecc5568bb480170a04141827d179e09ec5e08279176209d45d1826f044208ac1198261043e002c7788eef1665002e0058b40843f087c5a7426184c22d62119c23316cd08ae1158b76844308845c3426f84de2e52141cbd117c10a0613e827b049e2fd45fb8be317ca2f445ee8bcd177e09fe5d68ba515522e9a112c22516b607a45ae4225844a2d7a13ecbc303e22f1213dc24f04f22eba127c27b04fa093c117822517022e0c5bd8b6f16e22dac5af80fb16b909f613b8b9084f709d45cf427984f209dc1378b9284f309d45d042779712000c5c54275972e07ac5cc426f8442093c5c24221845608845ba422b846608ac5b2423384c208cc5ab426184c209bc7778eed166109be0058b3e84c3087c5a6424f844208bc5b94221845608845b1422b846608ac5aa42338466093c7768eeb165d093e0058b3c8467087c5a5422f844208945b04221845608845a9422b845608bc7758ee9165908be0058b3a8457087c5a4422584422d44112822b1dce3b94594422b80162cda112c21f1689088611082251dd23b9c595422580162ce2110cb47043f299c5a1400b94c62cd2004c00915ce002a10ec00915ca002a109c00915c6002a106c00915c2002a0fcc00915ba002a003c009158e002a002c005152e001a0f9c005152a001a0f8c0051526001a001c0051522001a000c001151e000a0f6c001151a000a0f5c0011516000a0f4c0011512000a0eaca6914ca2a0a0dcca6714c62a020dbca6514d229fa0daca6314ce29f20d9c00b14b600220d3ca550015068e526800a834328c4005419d945e002a0cbc959001505de4ab800a82d71f8c00341698fc2001a0b3c7df000d05963ee800682c71f6400341618fae001a0afc7a9000505763d0800282b71e5400541598f26002a0a2c6a5000d05063508006827f1a7c003413d8d3a001a09dc69b000d04e634c8006826f19c400141358cde000a099c66b000504c62f08006825f1774003412d8bb2001a095c5d5000d049e2d18002824b166c00341238b26001a08dc58d000d04262c48006820b153c00140fd8a9a000a07dc549000503de0038547000903d60038545000903ae00385430009037600385410009036e003853f00090366003853d0009035e00185390001035600185370001034e00185350001034600185330001033e001853100010336001852f0001032e28f80088193146400440c789fa0022062c4f70011030e26980088183107400440bf882a002205ec2e3000902ee170800481730b7c00240b785ba001205ac2db000902ce16c8004815f0b5400240ad85a60012054c2d10009024e14d800081230a4c000408f851a0002046c28b0001022e1438008810f0a14004408585060022041c27d001102060b5800480ff05a4002407d82ce001203dc165000901e60b1800480ef0584002407582be0012039c15d000901be0ad800480db0564002406b82760002032c0d50009018e069800480bf03440024059819e001202bc0cd00090156065800480a703240024051818a0012027c0c3000900f604980008077021c0024039810a001201bc083000900ce0408004806301fc002402f80fa0012016c07b000900ae03c8004805301dc002402780560002012c0290001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x30da13fc23318c508be14b846b04fe0a54117829309610cc62b5804d14d50a7e53a894b14f102b60008a73066200cc056829e881f173c18e85c7081d10de13c841b036e15dc21b454b8fde29d204ac1eb0136025228ec9b9064512f650384bc882307a421b43d183da0f421a7c4630821050e0f6818102aa050a004c009069d101e53585ed080d14060f58378866707ac19942e394d6189457982e28947090455f824487bb0f7410e84a30a0214720b6c1f308c6054c0e4814b02d9058e0b18a788a931c8c53845478e3e29c22a2c72114e1150e38e8a708a8300043d5420d841a2762109c213146514fe4228a748a7b087428e40e381c629aa29dc62314d514e63108a6a8a6f18945354535919229e2299c8d114f10a460ab82908a63000414f452f80061672296c81b14e514ae40c8a728a53213453a4527909629d2292c84714e9148e0f5809481cf039c53540df81be29aa070c0e114d503960728a6a86530ca4539403583d200d20e0c1c114dd0c9e1938a72837b06f4537408980060222144c1ed0ce9001e00382888a430cc4539432f865e29ca195c32b14e5147e4088a728a37204c5394519843a294228bc81714e514564668a788a27231c53c450793de29ea27fc9f314f513f60048a5689f727ac53d44f993ea29ea27bc9f114f50aee4f68a7a853307ac2d2404d809a15bc539427785760a6460b8c0f181a13dc14c8c17043e30346078c190c9e2fec5ff8be917a209da27bca6b02250a6614c84f709f20a645e8827717d62f4c14b846b04fe0a5411784b105262da454e8b6a89f30a645f28be917a209da27bcbe317d22f4413b44f59bfe0ff470044f38dba0b92258c4b116f90d761ae8eb689e30d7475a42998532301213fc27f175111ae2358bb689df205453944ed83c606fa105c207156e082a0dfc1eb06ea06fa275cce30e623392274cdff11ba380226acce30e6e3392059ca73065202cc19544d39a3e09cc68e44d19b5a215c6d744cf8e3629c2266c2b30719132e4d98444898f29d442584570f9229e222ac2f708aa07520e1c1c314dd130e0aa8a6e8983280c4fe8a86897b2834159843a869729ec1a58a8713fa27c225cc2b309c610ea25ac8d911aa2a1a259c2af08c210fa14eca6b01ce2a6c071427b8ffa158440942798d5a1acc0db426f8d6a1adc0db426183d21552127c45f0671088653987ef1362206a005c261096608841378275187e09e40058bd1049e2f6414e821f17d9002e14e821f04f62fc4603800b184112ce1198c6884c331ec63c84b304c231aa259c27518760b1c16782bd8466319a13ac2bd09660a64603827504f62fca259cc1d0532300c5fd8c1b181e2ac4606429984ea2fbc5e88277844a2f5213ac225049e2f6a112c299096612d413a82770962089225ac27f175512ce2358bb889632de40388b7a895f34ac0038d2c894b35940028d66893735cc24d8d7305e635d224dca7314ea1fcc6ba44039c5e100c718448f9d12104c745429b9da6087476a427d9db6002476e427b849e2f7c13e846b04f62ef2127c29b091e09fc127448f88d62eea244ca7914ea355c3e48d588907107c184447182a607240e1446f94de073403082fe88d72ecc18e8bb488d3303460786610cbe07520dfc09f012906ee68682571a1d01be53781bb00de06fa233ca730ad2245c1ac445b83aa07c40dc445994f6281c37289f288ab1edc40d445392422474543444f8e5a1cac17b444780020bb4223444d946a26dc4d0444b938626bc4d2444785520a7a222c9a7162a2682219c5b50e2510ae2158432886f179c2ae8554886b17942f381b686df0dbc42b8a728867201440583c4886339bc2348e70885f0dc41b581b8885b29ec4f58b1b13e510ae3f783df14e510a632481d4817729cc1988033088610ec05d807b0371109e28683c6815b02b40dc44258c5229aa20ec2e10372011c074436994e6126c1b483308837200c40481b680e301c45374419884210f420bc46108c606e2040c0730102115a20ac0a701bd104e25789bb14e510460a58338881f041c206c1d5000a0b82205c89b1ba910263318665150d101e2d78622880b1b6c36b8a8687ff1b6436f8a86865b225419643fd91da239c0ea43fb8fee259c4d043f989c60e321fac73d150d0fce4658a7887c70bdc40a43d5992e32b2098c8d115f2233a097ca6b025e04c4310434b94360d2a0e2ca6f038a2ae417f43d384d6041a1bdca7102760dec39143d18cfa19d21e6ce9d041a3a7a1d7c3c715b60f0a1d6cdd11bc90e2671d81f91c790e0e75e838286fb0df4539435586aa3b1a1c1c3551d890e061218ac5047d0d6e3b5835a86fb20d4415881486b71ac409fc6c7027e1b1219bc35b14e504be097833686f705140a086c2866f0cdc0ea43798bca16921b3c6ad06850d96495891707890cde539833702d620421b1c391159a0e4a19bc12f066d0d864d28b2713450d7e73784651ce10d7675884e51d650d6e411883110290d665398813162220421abc8e9150d0d5676082131d8504ee09c813b0d850d4e53781c515720bfa1a8c9b90fde1ac44d14343911e0d0a1a7ca3b14ad0d365398853137a20521a5ca21150d0d2637a86f3036d0cfe19f8a6a804f00c4013802514de09ac53782ff157207121a3c46506710d1653c8939119d0d0e44681b6838b0714537434190a2)) (q (ReplayFast.packedGroup 6 0x14be75d8a271d710a2e4a8828b126e1014297463594e60bdc31a81d48ca729cc17b86528d4729cc17b81d50f7214b2295c52b0a59002650f80088d4329e451185cf0a2519e605386788d3f3994739469d99220774649469b99c61cec6724699993a31fc25244a98952133e26e853c84ff37cc70342258b92133a10fc225043e09fa34bc04d0ad2037a34acc7f052629bc64f8ca10d0a321c63582768d270bc417686668d230bdc310468d9b163682344cc910daa324a017c0e3005e037a342cc9103a2324a2e2c8db0b8a1452340ccb9198119e60a782028ceb2154312467384d6090a32bc2790cad19ae4b3866a8ce3338c39f8ce48cdf053c220413d8a8a04f42674009938a0022336c9b9134119ae3d785408cd31324537466783c2078c0da42dd94ea149458782dc8ccb15d4292466384b205c4121465d9baa377232dce6306be16847338e750c5519666a382b71a9118ee31d8a7888bf388c1f88e2488bb117c22e46578cee0a2232ac4f7164e141a324c7290c91194e0ea84550f6e14ae576852a896f12dc24c84968ca31f14469464b84d603fa324c72f150d19166fb8e0a8c87382c70d464184d6061c11f463b8c760b9428a463f94ea0bdc0ea863d8f8a14a231dca7915f2171c30c463787b60f1231ac7b90a2d048e36281230d9518ce13c89a08c63396c7338e748c5f0e840dc462d9d26132474a462b8ada100c1aa84f1057a0e0c167445d88ba2a12314c72d03a909b61368a848c4f330466b462594e6159c311c9b90c4313bc58585168c3f1cb42a2422194e60bdc0ea87b90441186e39685c70a89186653c82e503aa1f1429946178b5a0a6230ac3db079104962b384ef024a1b1a309c7670c1e1d8227ec9c509f916c617b87390b6118462af82608c1f1abc35581b68c1715841304607884610840da4605807e10522f3c96b14f50cae1958acb065d178e3b385e18d621d8222ac45514e5139627284f68bbf1ac44d989aa882b29ac12f84148bbb053c25682b309722b7c21c45db854e14c22ecca6b04be026c06f45d7855614c22eac1c9039a06e22e9c0a70719174653982b3095a0ca22dec6b10b7726e422244cd89ca0b6c1eb84cc89971ac426545b98082062c01a45b586060c140da45b395d629ac02682fd01be029a2d8c3410e660bda2d5c9630f8e150217ec3ed123229ca10ec915043a1ddc17e45718146038a2b5cdd91be9156e6ec8dee8ab336cc6e44295852a36722aacd871b3912be6c38da2893712bc24d455399d233f22a8cce91a050dc61b88cd28a9f32f4669454d997a3362164c2c9195908ce1198c8889a731bc64444b18466320a252cc6f19051226168856b1c090b46168855b1be10b4616885591bb50b4616085551b950b0616084d31b690b0614a84a51b3d0a56244829505820b446a744898912362214ac4b1052a154c68a44b1891e154467f448f88b6153c675445b86e2153466a437186e212c465f43718592123c65742c9857e0b2464c42bf84660afc6424233856a08cc638436b86e22174432836b08b50de644785ad03d61bac2e5837888d7272c34443cd94961a4216cca4914210896112857084ff08945ff827f08d6305215ac225056a0b64600435d879a0d722b6c56d06b916967358e7a8b4739b473c45a19cd639e22cfce531cc116767288e608b37394472f45999c3e0b522cbcdfd1c2116566fd8e108b2737f470745919bf6383a2c7cdd11bcd16366d48dbe8b1736a46e045899b5637022c3c2cd1b250a1e68482868b0b342c143458399c233d22c0ccdf19e915fe6708cf68afb32d4664457b996e332a005c00b194915e60058ca28ae32ffc15a42258ae208945eb457197a62faa13ececb04f90b3e764827c858f3b2c76742bd9d923b3a13ac27519190a4e13a8c8a801709d40058c8e84ef0a4c63942758ae20af416782c704ee09d461e4571852631da2b7c29318e909f6766827c86ab3afc1aa435d9d5a0d72278cea909e10f3674383cc8adb3a141e642d79d060b5a201ce8105ad0b5671682d485a738ac16943899c520e242018e3487130e24720456b9bda156e6eb85599b8e15566d884d39b3612962448d84859b355416642cb9aa60b2a162cd510589126e6a682c089130b4424d84a51a9612246ad44a5894a35a224dc49b1aed0a1e68d82868573346415c42979a2e0a5a257cd1305290b462a982d1095e34442698d20895f12bc697455399f61546673854f99a2153665d84b19956123e64a82c999020afe1198c6c856b304c13f423388d608cc16482bf186a304415a423384663182235cbfd05b32f4c5f3422f96d608ba14dcb69045d09f616c827d05363b6213ec27d1dc10b6616c846b05363b5a235c27d1dbd0f361e68e9b091e3a421e6c3cd1d490b5e16b8e99091e3a3a16bc3cd1d450b5616a84031c710b561c48e4485a70b4c2018e3685a70e2472142cd859a0b4c2448d6285a712946b842cd893635fa165c2cb059a12246b042cd894a35ba165c49b1af90b1616282cb0912357a165c4a51ad90b1624d8d7a85830b0416284891ab90b162528d6a8583126c6bc4287850e0b042698d28858312bc69b42b985ae0ae42698d26857312bc69a429785aa0a5c2698d24852f12bc699429585a60a542698d22852b12bc698429385260b3413b8c3905890a4e1198c6484ff09fc16582c10572) (q (ReplayFast.packedGroup 6 0xe1403582f314f229ec43d8a230fea173453a83c508361444379896909f506ee53d8b17101e049e14184fa80d70e141c383a700b20194029806306fe049c53881bb00d6095a1b6c7ff14f5095e0f28a79158a29ec071887b0c3e22ac45783c50d26089e53989b90ad2146a035c1e514f21444113823114f61ffc100887b14461fd403584fb0a6617342e784ed0bce0a0c3bb810303d20edc2eb81b4837729e4538852f06fe018c029806500b20e8c1cd83a7070e0e140938e131bd2338c6e181170fa2329c53a8d9714f621ec51187f50a6617342e787c717f6398c5e8821f0ade18ac659857b10221444286850b0a0a3a9c3ff8e7d19721f9410382050fc206ec12b824d05f205446628be3045a31ac542836d0b0608cc1648cf904f210c434c8287062632c46c18cc10b0e33743d5854d0b1a341467682b91a020b2c14b8d8f058a36946c58dbb1b42373c6db858f1b9a16446f1845f1bee382c70d82d30eae167c2d0856d06aa1ba41c184f1080639d47338e5b10163952408ca7914ea1f1c29183c50ffe081c10287e104ae0be413c8151062629cc0a487209017257450284f88fff21ec50487fb8dca187a3faca7910f6288c28a47f382ca07523f4c87b14f51c9632a8a7a824f1c945388a7b14f221dc51185330a2a049c3f482f90be60d243e38a748fd329ec5118a3f085a0a0c2f982f88fcf10f4221815108261b123f2c253040d1c963f2890d12221c9453947e594f221dc4828a3f14f5155e2ab82608fc701a41e947e184a2081a3efc45f0b351f766c18d8a86df05cc35f436d86da0dbc542429d94d6028414e47db9c0e1f663ad8e1707111f5e64883ff19251f5664881df1925109602c8065040d0ba653582e915d210923e9c7870ec113ce6488c930d1213ca3e8cdff074e380208bcc0f181a045a321cdf70c860b4a1b7cdad06de36ba1b6cdaf1b5a0db43e7ca7509a229ca1b7c36f14e918f653a89390c791f364a087b79222241232fc7430d51044e089865f14d5185e37185cd0c2d16b62f785ad0dc61eda0bcc17902f606d2072c0e514d50bce1798a750fe629ca3e5c5690efa1b12104c0b90371015e101805704111f265388ccd09d6335c67647078ad21c1a3b8ca6b17ca1dc2318c4030eae18c2238c47114dd1f0e02287c1839a06aa3dfca2314e11eee53885cd0dea0c1a3dcc887111606da3dbc88b0f6b173414c47b399c6339426a8741150d1ea60c7800d05ea01043d447ad80820ca2241c4e30562120a3d5ccf3199a335a3d4c03503691e9e2ae82608f4b1a6c33881d488db11b4542431581560c5405347a39c1639d470d8e6705a61e863ab8e5a8f3f180c30081b68f3b0c74289479b85fa24341c847998292080a3cbca73056602ea3caca6f03822a7c0e14793937226aa3c8c2fd121a0e3218aca6b0ad20c523c7c0a507210146080805101fd1e2e6cb8a751b6e36e42688d830aa9191e1f8825301d2029a214c64708511e0615982fa80f3080c03c82068eff29cc1568520821f043c0888a8480bf398c2d0856d06aa0a6c7338e75080613c41c18a430dd1015602f805504011dde3e48a748ee30ad42fe476f85b618da042c08501060bfa34ac1f303a9196e48f8929150d18ae316869485370a6c32d4599853618aa22fc45f0b310e2622f83888adf18b42b7449b8cb2126a162c6590589123e316822f091e340a165c6590595161e32c8586852718b414942778c5a09da119c22f0c5a08ca13ac62d04e90a56117862d0cb20a521b8c62d045e0dc222dc62d045e116a168c22f0cb218b416842c1845e18b432c82c11b9112c6117862d09611bb6117862d091e33f215fc62d045e0afa15ac62d045e0ad210fc62d045e087a2bec00b0af915ee005857a8adb0a6c2b6435d85360d7216bc29b05ad100e14d84028b3b1bb42ce459b8dda166a169c45f05a50b5622f8e2105a91d6e3768e4c8eaf1bb4727474d8bda17c40db4749925214623a3c5ed0be20a0a243c48708260d823a2c1b9082e0ac421e4743830206140da473d8372105c157843c8e7306340c781b48e6f125473e40e581ca2a640714733897e0554142436b9b5a0dac6d7473194d60f7c397c04101bd0cae539804106551c9e671821b19c91c96535825305391c8e2888a4109451c8617682f103691c7e05384e307151c7653d86f1144613ea38dc5c707e51c5e12984a28e2b0f6c1b1464f981e193c60647118a1a0a32384c55d0e0f1dd436242c9845e18b463f82c88e0324e448245c58b8a29e237ec14f0df919e627186788dfb012c25681aa8db31b6464846fb86aa13c41c186e8844b1e1c37782248db71fac3f881b68af326e4319400b8c5a15e437d8c7d0dee1b6c00546fb8526002a37bc68518d51bb672385e71c9118b6618815118650a6e3168a6e845f08bc198829a88bf3894711845f0dd70fb453546e99da209f236dc27704e9198e13586628993132425f89a280cf077403381c48daf061c0c489a08c0b29ac30286668da7132425f89a88bfb303c0898c0c8bf317e42fe81b68c37186c53846c394f6222430f46bf807e00d230fca7b144619522e1ca710b86187a02ec02700ba00d235ec4bf092d14062e485008d7726744cb84fa8d73061c354c26b07011a9e2b489b904f204fa0b2c4ef02ca146a0b0c16b02c20fca1f6c92b07da29ca352c3a70371) (ReplayFast.packedGroup 6 0x11ee606811f08f522ee1668e6690bf36b442f8dae8e5736b46d786cd0e551e2e437878a9173368445648b78cce092a2fcc3df0bb114de4a085f90a6d22d64b38349107e0a0a02fce0b0fbe095c3d0805e9167341415c420980760822458cc9b10d5195653d895d0ca922b66db886e88ab248c22a447988f239c2454c3d51985205e40b89a2914f0f542a748959b6e21bc6ee4893907200143d2484d99862132448c00508d1213666687c919ae21322fbcd01052d025e04b852288f70484542447988f211ec0dc445585ee11522b2c56509dd0bd603482f484c317dc0db857704c1222e3588792806b010401a45598aaa1562194ca7307be0ca2041c23f01060902280c3490a0121fe4fd872490f321d40db47938fde1e4a2f0c6f10bc121d60f484368fcb15a44dc813e8b8b29e44a485c48f2f0f5c3cb471b94f2236c38d46ef8dde1f92439c5910fbd1f962e687e490cb09bc432487185ae1bea432c9b10fde26aa42dc87710c920fe2d785009073338c10d8ce48aaf15cc1378557036d11561c3856508a91f360f881d48ba7053c2e9405b947e20143e64027804e016a14ac2950ab11ffe37185308e5721740ea44f18e5a1cac324885b03a90e0e27883828ba7139c502843a845f20fc41c8bd1045d017e2e9805e859320e45e882c88537174c14d45998ba616622acc83f0ab1123e5e88839091d163e41f858e875b20fc1d6423397a208ca14acbd110720a521b8cbd110720dc222dcbd11072116a168c83f10722f443ff82d089632f4425846ed97a220e437642bf97a20afa10fcbd1043d0f5641c83d48afb20e42be400b9072002c65a8cca86ab174c1aa43838ba60e0a437c83f1b9921b641c8cb290d720e46584869907e373a432c80510c9219e03882dc80b7016c01a46298e5618a2021c043105921964888a470bea1c02431ca470bea1d82160c839107e2f446cb82c08df7174c1ae86fa90c3179c35e484d99de32e42a742818cd212fc140484b88260c9a2a8c551052d1be637c8969101921260388284908f052440c4845936225744d048438f0e00de37085e2805300a401b81c48073018c01c8208908329cc25683268ba73ae42e98eba907f370c1bb8dc48f5733743d5483d882e01441fb840108b9086e10d8217037120e665381e5195120de1ef83c4906b110c55b843e8c63382c31848078f42399a400c801100e06da3d6c3eb0f59154e2a9849a90670acc21c47b987962b5c1e44771836e1ee42a042b597a20ad43b847f78c423692318c2570c6119be250866e8cb30f6c1e4464f8fee1ff40db42b5856a087c3278bfa8c5b0abc2598ab7088513e60dc82b1061110be6d6842f1b5d122614b8ced1a0111b66d6846d1b5d0e2627c84fa828f051c21d4059871a01641ca422f8ffe0e243168659045e122470c42978ffe0a5a24dc7ff09350ae63ff82b88b0b1ffc2c242878ffe0a1a14ac7ff05290b063ff82c09063138c0a7843915be10ea27ccb0509f11f362f587cc905f105c19c482d80d200d20b2ca73082615a40b2482994f6282443d8506904b29ec522888909f517a62f487690ec1207e0a684630881206e2748dea8d0333c43d584eb0d0120662718202902f104c4b685e70875205664886dd1925204e53c87c511ae04c2366cdad10ca36ba30cc6cd15da1b2a2e2c5c50c3120463b2876d150d203e00281d480f701ec221429d94d6042c14e480d94f61b6427d480b89ce13fa3ffcd0f04c6343213ac27518fe321a2d9c5f10c210e4e28683ae817b29cc28b85b30a5902be05480af072502de05e80b707251e6e48682fd0f3602d41c647f3858614c22fbc5f70bf606da0e7c1cf03962a123f2c5af05311f8653c8513163214d23bec9a91602267a3bbc50d030e092a1f0c3e114e51d6e13985448bc329043c385e90bc11d5e2f487608e67381c70484e91bd6156a37ec25304810d5e47083568de70a7c1e346e994f21f1c53a46e38eee29e236cc89114f1104606884108d33094c1204695825a1fca208c279082119ae1c98aab07291956502859c8c6701e40dc457f936618ca29dc57f199a336a29bc90d11022412096c537025a14ea2ceca7b05762c2427c459b8bee17ec14141438292050a145c57505150b5616a859c858b0b542cd4297852e0b12149c293193d09d613a8ca08b3b1d5c2ce42cd8eae3972165c2cb0cb20b346ca462b85963642310c2cb1b1d0e261c4875a85a7387416945d394f2289c538426384c61df453545bf84a6199c12244cd941213322dcc4e30ba516ae12f86fc8b53060c39945838fee19aa2b8c49f08261ac422244d3911a16aa17ac2f50b7109ee13d8a7285f329ac1ed82f88953139c507436f80d20dba236c85d085e219434a44319cde39c4218846c87d31b8c2d485bf053108961128a708013251c00443878c4229ca1c2c3e909510dfe36c8c92866715bc26942318b5e173419942238ae229aa103c65514f501ae031805314f201ac14f837f040e08c4081894914e9081e1bf806b14f20e1c02c806500a6018c14f8385040e088c081894914e90e161b68a7086ff01ac53c838506fe160a2ebc5f30bde0a0a2cfc9b902c9160e53a857b853e24e41e4452f944613da22fca0514f504c60988a7884af386c169406b94e201ac53c83a704ae21dc407880d14f6288c3fa83490b9a06ea12bc37f074e)))) (q (q (ReplayFast.packedGroup 6 0x9ac0e1838108e225343b586c68a570bdc15b852a816f13b405840af816e02bc22b47fd87b602741c6467794ea171c46182f704d621242934301812e0d0c4478283111a0d2418043118db2222473e850d0c6e223c04b8343163e1c441d78e7d0a1a0f141f2829f14e6061c2a58a750cee39f40c3850d131e25ec3548883062119de33b86a88caf1a2c32b46fb8df6151a110ca7305ee1fbc2b2822085470a8c3f9478f95d6145a353c4db07461e3a33bca4108e50c4653a8a7314d60c643b58569024a19dc1be8311025e171c29a4097911239f4286888f0db2223438886a71cfa1b6443d88890e2229cc3fe81e9163e0c0c24a8485091a29d44be8a6b0abe260c038810514de09ac2d485b5130a025a353c637078a0ebc1f2829f14de09ac0c3838114e629ac2af8a750ffa033c73e85010be216cc537888314ea29ac539876b137204b4353837d0c7d07760e681dc812f09ac73e850d0d72199c04b8a410496098c12883191372222c0a886c712ba0ce40338416930b39f453a850d0db2262c4c3897b10560df428b83ed056e1ae404f86f112be0e324c1c97d14d61b644448e7d0e2229cc24a850d111e223453786a90b671ff413785b29303270c4e2865b09dd25f673e830303d229bc135891492f339f424684851316261c27f845909ce13e248ac253122925de139830684d30aac21e400784d20454003402b838600ac142496b92d629ea4bac6f114e125ce39881b492db0164104839492d714bc592871c92cb20b40da466d8d6219b24b1cdf90b2e1f7c2d0856d04fa0e0c20189619cea399c3d08257091e38324afc4e709fd256e1f2838c903b208440e48e391c623ac54348f3920223cc2a942a185421fca4acc1b9055e0c22070ca6b008e0434070495794f224e4098479d8f3a041a4aac12d05ed175653785d50372054c3ca40e58146039205dc0590175254e1318696929f029421283968d0333045388cdd0d01013e0278053071d25360eb8a6e92970a7c49e83c8924b0acc1cb43e1924a0f8210cc4d9043123f615b88fc928b324434e81af00a11bae20186ea928715a44df86ce92830c7428a449b999e126a0e7c40107ee073a49fc1b50b6a20b2497cbfb0bfa12c2337c41f082e19ba39ac7350b6121666c088588df7055c0e145ed94d616dc2f646eb8d9a1bea2e0c5c105310f961f286ea919f29e449e88ce8d3b32446498a6f0d3a24ba49dc6f109f521360f18716899f079438b41dd83ba1b1a255c4ab099d1bb6282850b1509062e260818a87ab2f945358bfb0bfa21a214bc2b50ade321c45884a507aa213465c8ccd052d17b653589230ad214e223ac14d08c610f2239c2831115071e3f686ec80eb053403a843882bf15a4363413594e6248c2b481350f5e057a09ac5ed0ed6183c3a681350d89057e0af851a80ff11cc23a810e80f701ec21d407580fe01d40e3492b84e624aa2ffc5ff10850f7627083dc8eaf1e1c3788756926f0eb42c849218eda2482136c689102a0752132c26504d904960928a72926b226444e852a924f23644934931924615a41ac47578ed61d5a297ca7b0de214ba24bc1870a1a125a497c1d703712486490892e924f23541728567124d074e0e98a84925f28e4500851884330864100492d8dc6115a34fce6306be1a7a0c5c213150d060e0c581828a5714ac539492b82ae0a1210cc219042a06e2493c4050d8d150e2a18547160e29c2073c0a101cd24760a681b88307060c0da485d94e615a44dc864f0a351b365208a7a8b17365c53a858d0b1636b46d786cd1b4a217431087a5123333b415c421b8e76203c10d4477981e303408e847688f711545f24477822e11dc23d48e18c422382389c1510e2515263c18548922b199c3bb49139b76163a488c55309d621a2480c86906e22402487c4d11b0524062758552902f205c4cf485994ea365c268855889e3216427848fd94e6248c2af835888ab29cc3f78454919f173c28a46fd85b6233a163c6670df909f6163827c91f71fe452389a291f312d41f9c515161e0fca47bc071063a041a23dc47b181d23d670382d291e71a6c23448f18c563692167ce0905a505160a281d4857b0af416747c98f9217da38dcb0f0e3523be10f84a491c3369446bcdbb10d923466f4855a919f0f5c1e245e98dc217a2466c7c70b05232e6fc8e0a90d332e4666849a8f53289427e46ef8bda1bba2abc8dd072d14062f880cd0aad035606a80cd0a0117863b585e08287108c0f081428b0b004400787a8859716141654287850e0b2a2c3c5850b0d0d561438586858f0d5416342bd86aa0af22c7c8690b1d23264348de290db21a46f04293852621b213ac27510d90ae668382b890d7327443545378fda14da3f3c8bf0fcd115622a8a7280b7220402d46f98df229ea3d6c7ad14e5059624f8164882303342084483804200742414883883e05d425086bc8b5316a453745839106160a147c151051d231e022810d039a018404446319bee18c2376c90d0e0105ce7058de91bed010e1788042812f02c404b416f82e605bc0da449b8dda126a021c173008511de23b8475037111e623c8e6e8aa333b42a8448f9bd237ca14bc48f052d23161ea854c84ff09fc169486f9b7221ba14dc7a105351de651a89b50ef21d2202fc5911bee017a460cc0f023a303245fc443156610f245ec26b0495) (ReplayFast.packedGroup 6 0x1de609281d48eeb045c34488910d391dc624f86bc83b30764542432f80620cba355c4e70575174653983eb009617421d1c4d707460e2a0acc6ab02b11d6e2b486c4809301243e04407880e0a0a39fc271021d1cde1ed86968e6b24c453947338cce1a6238dc7ef14e91bee2e388db11a51bbe34487cd0d3914f637887d284bb097429e46cb836e1f1c3b8467992ba19e21f9c3f314f11b2627a8003026d1a2e53c82e50f8a21dc4ab467b860a009a33cca07057519de30d863e81cb0f6c072466f813202c4291434f869e0502332c4e70a5d1846135850d110605f418183050c21195e1418a7a86df0c141b7463385de125a317c2ef106d184612888b6829707240a581aa8c1329d442a86648b330ac41d0838a8b2f37746fc85970fbe16844b085988bd3079427d45df84a6199c12443578b8e0d5c46945c18fb2234470445b38d5e182a2d3ca790b8e236c511887b0e361fd222cca7b12ba11620a0c1b9082e05022afca41050619b22a5c4a1069d039653582e101ca06e229fca730f1e14b2295c25f0cf1149e02e81b48a33207c56584748a031fc430844bd8ce229c2102c3d704090a4e1498c9104ea09dc6358ac3192504ce0998a72817302e4539449381a6195a0c1c183127d088606b8220819b03342d941b383661cd20e3c877038d12363c385e8857729ec27f8b1f057511ce4e0892084371cfc10d445194061de2227c87d0ddd04de09b8dfe8867007400c869c87bb008c00f869c8127139c25e8adf10650246048809308a10a6e72a829a871f053c1c743d18b4e17021c7c4ad09710cde12a83dc85a70b4c7038e0909d237542ad4313927629ea188c73305a50c1e0f984f486031dec28c42dd85660fe2153c2630ed60912144c2b7117d09067398ea710e1013e0278a70844726e42b4835a844309e44dc8158840b1d9c53983e507b629ac0ac85690e9a25542774141856222fa09bce010fa218ba078c50d0c6d02e6156877f017219aa067c2b30b71032607780e8816f028c20b8834809f39f428688891cfa013c53986d9051902be153838c809f013c128804f1cfa05f42868a6f04d6092c5378e7d02fa1434250841f0d7a0c0c1828666810729bc135846e809f22240278a6b0db239f42868637060a0c0c05780830c29021653583db05f2094c05384e3005e1c5440f806309f1020e53582f904a6199c078824a809f22344478083009e02dc0db864f010a257452085b30bbe20ec53a4085810a39f435c8a6e816f39f433e8a6f0632143435c408391121b640418e7d010a0a32041c08304d629ba042c50d1cf9020e2b489b9111a223c13c804f1cfa020c0db864f14ea1f1420f814106321dac1ad85010b6605443638a6f03aa01c40c384bf03e201bc03384e30e89020e73e850d010615a436c81ed013e16d41b28e7d009e25a428689b9111a223c13c854b14ea13bc41089ab14de290435c40838ad226e4446888f009e222443d86d91cfa021409b82ab159a0adc446888f04f2222436c8e7d010604dc15b8569137222344478279009e25a405b8a41040902de73e850d0d7229ba041c1b70e9a21740f483e50c12199c28687b9078a0c4c1fb8401092a121424681510482020c220825508b9021604280cf0a1a138c2a58a7514de1ae452084731042145c27782b712b5021613c81b70c9e18442b489b91cfa021452086f106321dac1ad81510ec21b1c2868a6f04e6046c53a81870f8a0cdc0ea8365083e019c0f88485105d021630880710ad226e473e850d14ea0cdc41183e506ca29bc28b84bf0f721254242826b056e0fdc2008243071a1f2c04280c902a202da102c54b14ea145c41089aa826f15a44dc888d111e09e4027887b163e1b640a0813682b319ec38341419cfa143435c8a6e826f2904378874710160e341f2854b14ea26ac41084ee826717c4308855f06f902de20f845d067102be73e84930e6e18da04bc10b0445013e5378097068607b44478283111a0d2473e850d10f62c7c36c818706220bcc1818305090a123417785b514ea29cc05b8e7d06220bbc5398a75012e0d0c0f685b5091a0bcc0c384bf111a0d24286887b163e1b641808157026e1a2c0998677009e113c17b875b0df607c4142802b00e202bc0f88e7d0eea0c4c21984e7140e19ba057ca6b07b602742bd853f12f602bc73e8187097e11c44bc40af815e06e44a686cb12a61b22027ce7d097e061c18882f311120bbc539830102ae025c1a1868b0cee04cc09b888d0692143458f86d9009e07c4396875b050a00ac038852705ba0a7c4bd861514d61c1c2388978809f025c1a1830102661a2c09b8157111239f418882ef14e629d40f685b5091a12141798187097e223c141888d0692143443d8b1f0db2013c73e84bf030e0c040ab8071050a09aa027c52705ba0a7c4a4857b131625ec30a83e514d609ac29682210e0e00ac15b8471101613e402780990206018c1c740b78cce13b404f8279063a02dc3198157051225dc183854702a224541c0814102b229ac520878912be08141e884730e821cfc21d89c30cb614aa319ce7d030e12fc319802b04d518ce73e850d0cce09e45398187097e0a0c1a48849013e199c73e850d07b621341298a4112be02bc319484994d6212473e850d04f2061c141834909060f44539813304d60e041258251063121260dc89b90ad2)) (q (ReplayFast.packedGroup 6 0x29cc53a8a7914e227244b387470c2e25a40db81e90132050c16d409998fe002c31c8931190e2394442853b1b0624542c38ccd14f629045388a790ed229cc53a878713921d1c30b896908361ac44d48e7d12ce06dc2b980fb18d623bc1b68dd50f121e0c27583d70cf20acc7538de904e601c44e0857b19ae365c2c58919075a1fdc40b8e13078a02641eb82b303020fe4390409989e237541eb815502a61c8448580b101320d8c1e944f1850a1f0426489b70b620a6c46b8daf10be13c426084e30e251d4653d8a410ea1051e1bb837505b6199430381469397073c1e4434f80b20d3a0ccca73095a0acc53d82bb0d56024c4b6819910810d8e0318362921737a453c842f11ae0a6c2d886c9136e04fa40bca7b1112242c4824713871a205c0558712939329e453d8a2306da0f5c520867905660aec2b886ab101a024c0ff838c870b12b41598191033e10fc1c2883c8ea31d4408286b50c2e066e14188e28323066c0c881c4938f0bb42ed49c18236033c5f149bd86e21542436c68908d11dd66c5886c823722a43ba83328213046c08486c683b337fc7008307074a0e740ec49bb9152231231ccbfb0c711a0e3418318936b0a0c41749ad910616a42da486d911621b248dc159036d165e6ea85969217246c485834a9353270c4d789a2934f04fc09649a58d061d6a375c5a111ae1baa4a1c68312851fae18e864a8f631fac3d8499f9112262a240c5e70902104c2224323895a104c1918a7292ef138c49247a3882e25da24dc49b13ed1bae6fb87a30dd5267665c895e81cf29ac08580e69333207c27c4993822e1a724c8c91519721a023bcc59f0ef1221e6c58886931b0adc3f349578b6a220a411ca7912921a82365ca79063a208a35ec6cb113a255a160c3f5114e154c6cb8a750ab2044c16043e3830e1af2096ca73025a0f8a4c5c9170e0112be6c684ae92d7092456082448fe706d416d87f28f631ec426947cf94f60d0c4b5472b8e5629d2217c42f0f9d262653d888d0e3926164be858e8f5b0acc17887ac93071bbc453486d90da25f66cb8da092f322ac6ea417d82fa0944125492b8a8a24ac2a1475b937e1d6a20aca6b07b610524bbc41f10690ad615a886b18fe0fd23f0ca790b9e1f8211fc26b047d1cde053873692c31dcc543495f918a25542fb495b87b616e2474c3f518d6094442a48e591621bdc10f416b914e1bdc2a7416782ce05ac28b4213842623a447281d48fc329e44a487e089e313c43144955999a229a4a9c441159610f234dccd71231087e10f886b18fe23ba2bec57d0d350a1e2a688010a7624541434233926208ca436cdbd10d923266de88c88b1f36f42c7462b9b762322252c62b0949222e3158da68c43188425248878c42369a15cccef057117de67785f685270a4c66248858526331a005c293001509d613a8cc4900309d4663454d84ea002a164c2c90a99153e164854e86670b2466142b5856a0cca2b7c2b50add087e10f83328f7f1efc53d4535853e14d23b8c41f0ee11b2e40086ca907f127c44547d98fb229e23c7c78f14f5208e4438822862f0c5c5394097812e29aa345c0f70d15124e06b849287130e2453d45e9910a20fa110c5e70bd1033606880cc81a7034c11047018fda1c022cdc2db071914f6520859b0a79185e44786168d3714ec34d494d830e1dc2143c8b3050d1a6e34d8286927f26e451f87f913411b1638786c48967179c4ae84b288232024208493d8082061449dc2f1105924c610f856e8aef0b6c06744cb9482257426544118aee1042490c2830a22111248aca71199a13ac40540a38216028c07445ff948e17fa488c4ad0295238e1a1871c91b70b840744859852632e40058cc50a75126e43d8a7888b7116c24d464390b229ca14dce550b261f7c321829a91a729ac1f880e291a315a43f348c387be0bbc1e348bf94e61b6443d82b301751e76080829f0f39126e488849a917329cc15987ac911729cc209856906b11e46539851709de0adc3c843a7874e0e2a3ecc5cf127a144a3b1c6e10ec61f62096ca6b0ad204b243fc1e50c3e29c240cc0a7103121f636c8a7a90df259c222455590de365c2aa48778866205444940cf87d6033a43aca7b111e25aa41fc6f5107d14d62e7853487f3027c1fc454994e206cc2a483408e5f29ac05383eb04a61cba34cc50d0d311efe511834909f5143e3df842c88db0af4287827c8227303c6068117022611b239dc73b14e1167e53989230b3d21c60b886a890c7259c141896910e90256333809490bb09ac48a485582e20c6a3c7ca1b10fd1a8e28686b88d371a044594307860e04da2d8c78f1bfd16261ed83c4894b16246cb8da487eb0ad425241b390a621440d983f50b611596539869b0ce20bdc2b286a2878716d41e147b790ee1eda424cc87116105de0d18177033a2a1a41bc7890c91091e0f286f1048d20ce10e8340905f29ec52083128b3f29cc2b4859e824b29cc3fc8a7313720492411c9390f8e144a405ccdb19e1057e4dc815e8fe32304449469594ea365c26888b8824b29ac53989170ad21f9409286948bab020c2ea47d98f061d82377c8150ddd13fe37884fe8f9b1dac3e647d3948229ea3e6c6b110c504f653887870b9e04f232ec4e90cb91f2e52088448f8301c433482848cf319e453d478f91c6380218bc923062d1dfe4df86830e0d) (q (ReplayFast.packedGroup 6 0x10ec2fe8a411d4e384c27c804f07d214ba27ccdd51b2e29d42688a7109d63334498854d0b0231ac10f8801122a36042c3858d075a23bc14d88a907dd03ae5fd893118d6087c400891514ea13443f78d9709ae29c42758ccd0a9a16042fe8a7906da375453d8a410dce3a9c7098e7d01fa31fc5f2833307de0b2c2c683ad01d624f406c44f58e3a1e744c3886687d3094c39b86c4853726e453a87ef1baa0df4075829b17ca1f942b484510232101436340eb98d6087c1998cd71baa36041be8c6b06be398c72a829b0b2e37fc700869511ce0e846c586ef137903660a1857680572fec4988c6b043e200448a86b114ea1fbc53d8a411372132413584d11b2e29c42758ccd0a9a16042fe8a7906da0f6c6ea8a230dce3a9c70984d701d603640f885c70e5a186c27a85470eaa31fc0ab88ef09f2107c0c38385020a00ac6c0807100d2105c2c3860b08ae16341d683e911521a74161885c87d30fbc1be829b009e1c741f4828289f329e453886e718fe03ac06c84f503e224c4635821f1002245453a84d10fde365c2758ccd0a9a160452084d71cfa16f407e85e717ca0ccc66b83ef0596017c2c68551075a0dc42718253014e0a6c21983dd01be0df419284f882db29cc3f7816d03a9043608680610f39157e46e83f282db0bdc3124081810205b209ec609027903f653c866d01fa11e228ec2b10d390a2627a86c905d6118c14444059bfe380427a88eb080908ce11988b086730ce46ee44f1875a164a26ec0db1159135e0c88a78868f29cc6c08346828b182431f41238c32048c0a244c3809a13ba259c90103f112760a981d70f2912162e68512823b018408e83d288f31d1c30b828288771e2400443ef94e23334275869a81fb1da4066802901f90f1672a85870c421fdc1d688730789097624e84dd07de09721f8c2b70879049653585f50d6204921f6c6af0f4d0f1672a842f08f21baa1c2c49f0c650df66c08a7314ea365c26888e086ef2f9449743638bfa2fec497816a869f260c2a943479b161a5219cc45b03f1072e344881503950cbe4be88c881cb008400f801901ca29aa194cc0f0cc23032146c2ed05190c3e03081c48617365c53a88f103990a3602584ad05520ca2139c2f30fde1742127c6b10e8e084e4b4828308361e9a02fc35f1caa365c53a8e7d094a23c40e683ad00bd0816453855303f336346d0878a83bf339439d8ce283a3008c010842e81b7036406d872a81ef03d407b872a839f006400d842e839b235c4878774832329ec37381908397203c34e413d827a19da0e4c3f10789041653886e10b8e1cb449540fd820a03f43b0419f8aaa37720cccc8711c90646520867882b706144164113822622b2044c03b065d00a63a7802880cf044c46b4029811214343a9806714f229c43c380890d9a19e453a802904e601c411e8505038a072c0e6883d0b7a06440d285e70671019e53c8a710f0e29ec51180890d9a29d401487ef0ed219e4228827300e20c642b485bd137214744d481510bce1b1c264882b016208f428281c500ce077c0ed883d087a135c37681f907ee20dc3f5892a81131d4c0448a7a828f1fbc3e540898eaa022207dc017002a1c8437e40b1856e0acc29f4089811229d40148a7900e202c42b98147137203ea0a3c7ef0abe185c53840b1805226e404480b1005229e453a807101f71da4139856902ea051c25080990fde12fc20f8191135a0714319837503a2067c07d89430f7212ac12781ce828f19fc36781d1038902c60148569011229d453c82730ed201c426587ef1372290422880310b7a26a41fd8171034e20ac0c881c50bce25a405881cb039a07440d28a71070a1b3c19c8783144613bc08c867f08ca196c32484c1042502263aa8088821322b446440898d6200a43b4808913720422044c08904e601c40148a7914f629c45118617028e16a453d86d905b607a44da4147937200a4383815114f629e4538861714ea056436d87690ad21b1c03880890f061e2411189a504e6051c0c38088828f071436f81471446107c04c85690ed20a3407d8119078a0ffc2608649090a0d1c10941478ed228e450187488233247c42884ee81f70fb41ed812c81630de413040998bea0262044c76914f200a453a86830632054405886b10ad226e4363815b0212088c3f7827300e229ec0188a41034e16f41fd85e7040a022452085bd0e8e1fbc018866904e60dcc1ba80fb0e8629ba07dc285098629c416d861703d2157a044c0fb078a0f242f382b3061e0c2c18682ed067212cc21d84dd08c610041fb845d03b6071411c87430cde02240dc40fb9056270c22889b90d621fbc2b4876906fa145c48f865b056e130419d84e30e0a234423282128113046404440b18bea29ec04cca45133d00c635889b91482268a014ca7914e21d443b4809914ea1e1c1b68a7314f6290433c82b304e601c43aa823d0c2e02c42f3828301f600c41bb83b30cca014408087e70052105a018c273047a07143b48a7307ae0acc27180590fce118c20b896d0062212c0ee40b194f229ec5118a7307ae290433c82b3057615c440682fb03fe024a04cca7914e209cc038809914f6290433c8a73056612b4021814702e207140e681c914e619e4256836d07ae0acc0cc85e7069e139c26b84dd0d86272a04cca7514e229cc4e485e701320bbc4a6409994f6) (ReplayFast.packedGroup 6 0xbb43b7424394f6288c3728389101a223c44687110af107b64dc8a7b144600ac135893d036a07b4121850d0a220e2429284448487094c12145258d660d0a07ec8d701f90e7e53c839f06da29c206dcd8b061636841bf835d0fbe37742d088ad0536073c06d827d060e14ea1cfc181030a0e7c2bb8a72890b29e4511848489af1114355819681fb164407e44c7863a0fca260c7fb14f50e7e1cf8a7b031229e44dc8a710dca1b0c1f4c70d07d1119612e827c873f0e7c3f78a74873f29e41cf836d14e10e7e53a89b9005606240c38a7b06be398c63f84d1073e29e47098e7d18d609dc67c84650a16141428886d7108a395422183c91002074a232c181030a0b6c23282ab12b511960158185157e16fa0e9cd971baa36046f48a7914e23334275800b06aa16341d6891511660df41bf835d0fbe37742d0834705361f2413e88a903a60972221cc6b11de0fd4207cbfb03ae2f921ffcc9119261f5434e81db034d0e7e53c839f06da29c21cfc185030215da0ebc37910c5070e0a981d7038507660ec82b4873339f420141d3880632443ea81d2870b1e143c68a868697229c4c9816a85ff055c263428194e61fbc33a421d83ba0712054c0a908790836315832f09a21f720d3c399073e2a120cbc9b31372104c05d410d881e0fca07ec7df0a7d02de15b87fe806f1e243d4402b94f200ac1b68a70805700ac01b85ff14e100de0d38a73006e12fc20f849f0c6500de53d802b14f222245228a71006e01ee2f3871c806f00ac53d8a450d6229d440289a914e2069c539820d00f615c401b80fc80f729ec53c8a7114ea10ec01588051272222426b8a450cca288c358826b034e29cc15986e7088601ec23082e1016e19a42648281136e259c4b4879f0ec62414361834b02ee065c28a88f70a4902de26b81a714e60acc0158a7914f622245228a710cca110c230807b05c2288c13583eb0dce043405b830907160e3402983b502050436538826b14f2000c030810d07a61f1418e8629125508360d38a73030a060416d80ce834f069c26b8187137212fc1358a71005629ec5228a79111214bc3738a23104a199420f8385097e27f453c8a71144629d43f689390dce107c10e8889148a1d9c358843b12d2261c4b3879f0e021d8c48488330982149431e807105fe0ffc10684650ae615842b382830c5217344954573931a145a2b6cde906b912762c988cb058a127223cc5a108f10b4614d82d083830dfc2ad82c5059e0fb20d3ca7114ea00ac53d8a450dce1fe4358893f12d226e41fd879f0ec629e444488fb0bc6069c10e89a90e0224241a5403b807607020ecc6f71091074e73a880704ae19140ec800303a515361c585990d4908ce10f86f704650af62d282bc899b0274266453f8c8a127229dc63104b913e66cb8a750b1a243c31041d39bfe380409b83a5073a074a27ac7c70d410d761bf8df30fbe0d7424ec5a104ae11e614d880705a309f473a82d0840b384c6f4837f0fbe168414d827d04ba100c73a880704ae19141ae8dff1c021f446f983a11bba1a7410244518fbe095c1f6c5a1100e0af614d8e75057a0b46201825c845f0b44704822e8793321c43542cd859a168a1e2c7a10b450e0e6fc8e0c86ff37dc2ca435d9bee3832199c54d0b01002e00585808647153429d42c9801614ea14dcea70ad90a66753835c84bb3a9c1c140ab81560a6211ac8e314f5075624e8a6e82330464539411b843e046a0c5c4a10645024e503809282d3140c12e41678be20fb209ec373138d041608282c8824703743454105856a0cca07ec72f01b103ae129873680bf1c843f94037948229e43a38479006e202402f402b805629e453884d714ea03f453c8a7114f629d421d802b1292288c37385cf0f0e151439485c307b629043f7813d138603ac4c3897b131e143415d880d07921c0c37f84c10c22048c3e288df0a6903ae53d802b14ea03ac53840fd86da29cc15983db14f6288c52086e70ece1ac4421853d0bf6203438e86ab0ae2238c3fe81ed0e4222fc45c860681d729043b386b10a7a16f2015ca7914e20db40158a73127a0362072c41f012f12fc1c2405f80520fb2015cde90056017c11a823d0a1a29d43f78a7114f6290437384d70d6226e42de80fd099211bc2f380e508e2138c0a0402b9bd200aa02fc50d1cfa08b411e8a750fde365c7318a7109d633345fd89310a9a16042fe8a7906da0f6c6ea8a7b144629043738ea71c26135c63586b1137216f407e821f099231fc2f38be5012e2004199891507de0b2c02f843307ba072c09b8105078a01a406c8d8080bf365c53a84d10b1a0eb410f8be50666335c73e835f1cc639541b885510616017c4b18ddd0d2a362c6c080e1026e138c28c402b805605c41358a750fde29ec52086b113721324041847101d6220c1b7830310b903ae53a87ef14e229ec52086e709ae16f407e85e701ca138c0a0402b84d629e45388a7b14ea10ec26887ef1b2e13ac6668bfb126215342c085fd06da37545118a411d4e384c26b8c6b0ece1ac44dc821f0992200448a802b01d6107c1c28d810b0e16341d68c7f09f23244649868906fe20540e586df05ee075408587c505362fec635821f13721fbc2fe833317ca094c39b831908a2046429f81670e0a05a40c5429b87de0a6c02784f489f32fec538836d14ea26e4358876714f6))))) (q (q (q (ReplayFast.packedGroup 6 0xca42a743e999722fec10f8cc119ae2f8c1f484890bee001441c88c10a9d149665c85248a77094442a4525918a11b21f4c21f19822f8c5358cd7091217dc0ef83e889cb0b6c4bb44d78a221aa2266cbfb17c629ac2a88329052d13063cb8a72892309d4191448b85a219120e0c3d705d506a66ef8df30706070427481a8865f0cbc23cc37f08a204a432e864486d7138c2ee40dd99722f8c1fa88a701ba29aa0e6cd9714ea22cc3fb81cd11ae12240ef836a88db255415c446983f23772194c3290fe106a672a81a8881f103c53944598692187a160c8c108b509065f183f5199a32e44538a711b2e29ac16081df0ce21cac2ac80dd91e6037412042999caa0d7c14c4431883e138c1fa84b118d6045c46084a11331109e14187be882b29cc3de89bf0e69103e4dc87348243398c6f4837f17c629ac3ef80db0aa2229c258811f981e3034168811f0242191412b808487f31f6c45d835f05790c1e2a880da85a323041948306859b0b3416843ed8b9a0fca1f4c4690a9d0f261fb8426874b0524390439d813229e20a2ce551cc60d7c0a241c19caa375473181c086cf0f5c1df83c1032d0bce05c891c85d70dd41fc428986fe375409484511bba191445681cf060d07066f481c08353164c0d4427392be12242588259918220e2120ccb90aa61fc422d41a9858a23d41e441459baa036a094cde906fe37cc1c18450805b29ec511802c81b329ec5118828810b398c2188478805b21ec27b402b878a0902005ca7100160db453c400b94f20bac0158cf914f629d40a2802d01b2174413982f314e2288c1dd840f18fe1a144248801122a22cc372867906ce26e400583ed077e256c15b8467010a06a420a400b9baa0df453a85d109a2365c53884eb199a00ac1798c7f001633e46c083550b1a0eb46f4837f1caa39f41af83db1cc609640b88e130fbe168414d827d029e050c27180a704ba100c73a880704ae19146ff8e010fa20a241d083a5073a07cc0dc804500ba1f0c074876f094e04a4376430f84d60c3a1ddc9b914f626841c486ad008d0bae1758a7885e7143444142eb856600b42568a7b14e21b940a2867910610516015802d0a22198a06cca7101b20db453c40d981b20bac5388a7b028a1b9433c8a7885d7395422c83e90782384c1dd802b1baa29d453984d11b2e360467c8a7109d6333453d849118fe002c1aa858d075a26e41af8e7d1cc60514179802d04b21a1453c8de9081e2124400891511660df41bf87df0b420a6c39b895b04fa0adc12e851705d6100c42b8e75100e095c3228307118d103e2b7840f126111661f48a7314e212444dc814505e6268435986ad14f20bc653d8a2306860e2206cc2f101b10fb6015802d0cc50c261848ddc87d300ac01686628793398c72a835f07d90516015802d0a22198a04eca7512920512016c02d07d229c404e8a7314ea1fbc53c836794f6179c5118389083e223c4468578813b00b422c848b14e229d41f48a7907d629ec37285e70576027451183c90c0e0e2422281e906cd116653883e9005a29e41f58a7b0dca179c121809d1446181c40682f10c6d0fa6135802d084200ac2888381005614440c285be8793108c4dc841314e61eb42668606873f1eb4539433984f2111216bc2790f250a6672b8e750d3e0a6416b825d08d90c9e73e82bc86131f241a3424394f6288c12142ed91de0fd45fd841117c9090e1768a7a83db31ac15a827710021a0445988f11bd239f41ae80fd18fe0ce20e9c5ef0f6d05562f987b681fb37a453c83dd0d120dac36480fc81b7365c6f480db14f104ee2eb899e805b29e4538836d005a29cc121402d94f600b409d81eb12ce09e401581550a1a21320aaca7914e20db46ea8d9714ea13440158cf918d609dc53d8327050e16341d68801122a22cc372835f12ba39547318b271cfa31fc22183090d86055209dca7914f600b409d8997073e1b6444480f1028616d209dca7509a2365c53c8a7106da375453d802d06be257472a8e63164e31ac13b802b19f239f463f84430792200414389150b1a22cc1d6813b1112055209dca7914e20db453a84d1005633e4635827714f600b45938c7f08860f244008e7d0fde26e451186e506be257472a8e6312ce139426081ed0a16141409d8a7914e20db4121413b83a6384c1df830904f217341f982530e6e1c2c38680a70a8e1c543c8813b11da0bda1cfca79137229c41f484c0864f31ac15a840f043d0556709815514f229c41b6824282ab0df40aa850b0a0a074a184c9b907d1090e06c893c83db0e7c01586a882ab37a41bf835d0fbe377415e8347100e1f2412b88a90077191421983dd026d00b6016803b03da00ec01681eb02a907b653c8a7307be29c404eca7b0dca288c15d880d013a1e020aac9b914f229ec53886e514460aec1c4888d04f20fa201dc02d00561444426402d94f200b41b68a70805b00b401d826b00560e7c2888380808f223c446864f0af100ee53989b914f229ec53886e514460aec1c4888f111a09e41f4402d94f229ec5388a2305da29d453c8a7b14e2288c37282b307b60e7c0f6824307121164355880d111e223402c871104f2111426b841305e61c84184877d02aa011c3348327005a00ea176ca3f11120e22121c02b0a220e7c35441ed94e229e43f782430a220bb453c839f14e207b2176c011002e) (ReplayFast.packedGroup 6 0x37545f1856f197212446c08cf906aa0d7c72a82750ad226e463f8e6303b233043408cd7116618841d680db0912338c67281df09aa12f43a082f713020272037ca6f10e229e45358a7514e6009c01880571c2637545f1856f197212446c08cf906aa09d463582b50d0222cc31083ad00de29bc351406f9cfa31fc1fa8cb90d0222cc660806f09ba333466b406f9cc637541af8d811caa036a02bc5eb133d00c653c803110f6009c53a8a6b0a2229bc131840f115e21fc25140319baa14445f1856f197212446c08cf906aa29bc53a8a6b04ea21c463582b518fe330434083f511660df431083ad14f214447318a3f1c2639540188a730d4614444dc86a904562c9c73187ef0ad228fc08c844b1c2628d451d8e7d1baa33e41af8e550f6604a46ee83470912333466b40318d4639f467c835f199e335c6f484dd068e11e2015c2c308ad009e53d8a790056009c53a805714d629cc4918a410ad21dac35885bd080e29cc3f78031137204ca02bc027005629cc53a8a4114e2015c2f385bc80af00ac0138a4114e629d473184e31baa29ac04c8e1300ae1fbc73e8bfb06be36045378e5517c615bc65c849104ea00c41358c7f0cd205c40ec8ccd08e2020c660868119ae05042c3858b022e1c9c1d684b102d6246418340578056009c5208a7514e61fbc5378a6b063215a43b580310d6226e42de815102be19a42f3804f14f2009c535876b005629043588a7314ea057c3f780310b7a1d1c4dc82230ad204b44918a71125204644e2840513861ecc6668dd51cc604947098c6b1bd236045f1856f1972124413a82b50d02161c660802b1cfa0d7c72a8cd7123218841d6859108a219141be404f89c608f4116823b03aa015c0ee8744805729ec53c802714d629d4015804f0942107c5388a73119a21ec520844f0e3a109c297897f11fa174a027ca6b14e600ac491802714ea15a43b587ef1482088c14085670d6226e43bc812d025e04d42f6812b1356209c41083348077041408b804e805729ec53c8a6b14de009c01d81750942107c2a58a7514e6290404c8de91c2636045f1856f1972124466682330b0e120c3428dd5097e2fec1af8e5504d6398c63f846f03b210c409b883919821494462834b0aa218841be8347075a164c3228ddd0fbe095c6f988070fb639d472b8e65005500ee01d8a78809f32e45f18c6b056a33044af808b01ea072a01dca7114d6009c539822314de09ac0c3876b0d62057c25f8a7503861b2463f8a2301320c647318a410a1a1fbc6f48dd509a236045f1856f1972124413a8c6b056a1a042c38d970b1a0eb44dc8e1306be395466682b906fa0dfc3ef85a10076013c32283130a5e095c4b48747100e0a3c12c82990d0e11ac49487db079a285c6f98291095237740d083470a86171c2ca403b9bd20dfc06d845100760ca2013ca7b14f229d40138a6f10f601bc29d887f14d6103c457406f94d601bc53a802709d229cc3f78e7d17c615bc65c84911b0233e41aa8a6f04d62fec1af84d11caa09d4635859f056a31fc34083f5116618840458d8b111626146f485910276144473181211c261f7c2d0829b04fa09742018e75100e095c322862b0d2904ee535808514e1048646687ef127205540e982830af1040643d893904620554213408b99722f8c63582b5198229ac082886d12bd02165118a730fde159c42889b9124615a41a6887b070208ac1b089c51042209c37d84cd0ef61dcc1538a8703ca1e3a037ca6f0d45009e53d8a791baa2f8c2b78cb90922360467c835514de009c535848b14ea333411988b30c420eb4539813b0a2229c429d81e50a7e384c34285050a1639f47318bfb06be395463f81d91982335c1be80db024209cc4af40279bd204ec535848b14ea39f42888e631baa2f8c2b78cb90922360467c835506be29bc72a827518d60ad463f8cc10d020fd44598621075a009c7098be30ade32e42488d8106aa09d415a8681116618841d6857301b5009e53989b90a0a142c3f78e7d0a22138c6ea826b028633e465c83bf07720ec41e0899f08ce17cc2f782b7050615e402c866b05d61b5c369800107fe06d44af837d068e01a4013837f1bba0d4c080806f026e232c6f9808b01820b1447a80848a7f288c444899f09f617cc2f78282891729bc351413b94f214fc5398a6f10e229d4354822b1cfa398c6ea8cf914d637a42458a3f027624fa245cbe30ade32e42488d8106aa09d463582b50d0222cc31083ad06be3954709837d091514fe53786a284c729cc3f78a6b04c6094429f87af081d09ce13985810961165e3be89b909ae06241b0459598d62f8c1fa8cb9056a330466b8bfb065210cc40a81cb112600841a5855086532f8c1fa8cb9056a330466b832889170dfc5fd8be314d611e41a384510916041212cca7314d615a44d3423397f62f8c2b78cb904ea29ac340880b04b208cc2c0c1df112115ce66683e88acf29cc2b4862283bb077418742bf893e1e8a092ca6b0ed60492082ccb918d60ad46608105057e137206ac88f01a9137624487271972257c244832f897a072a144c32f09ba0a222a7c8ad0f16074407b86ef10d114fe5358a73124615a419f85af0b6e09e4266ca7313721f943bc42598ade32e413a8681101609641194329914e133215cccb917f6087c6608ccd19ae29c45f1856f04ea1a0453589190572)) (q (ReplayFast.packedGroup 6 0x22cc3108bfb004e29d4535880514f237a449c815503a631fc14183f5088a00ec2098d8b1116261407d80af14f20fdc1d583b508021aa40c281430946093412a845d09c60acc21c883503f6181c1cb88dd013102be07f87211b2e3684057820d03520264279824081ff29bc01381430d52061404540fb83ca143a057cc6b17f6044c2a7408b85b60f5c1e7408980c229bc0138a750a22135c51f806f94f206040c284e3056603ec16d83d70e86026404f855680c3009c53780611cc6384c02786a31cfa015c1af8be30ade32e42488d8319f20d5413a8c6b056a1a0445986211baa0eb45fd8e5518fe0fd401d80da80c3009c53a8a79013a37a4537804f0d46015c1358be31112398c03085e70c0e07a40c280690d520ee453880ff14461b2c3df4061813a050c390835f100a0f5c73e856f197212446c18cf906aa09d463582b50d0222cc3108dd5075a0acc271826b17f6395428c806f030a08ac3a182db00be176c0578059032e1a740dc8d97085e1324460806101121fdc63f810510d206f446b81f90ab211241bf8ddd0ab615ac666843d07060b3c0fb82c5100e0b34671822e80df138c28c809d02861c841eb82b304d61aa41df805905ba017420b8745022e07bc124405d81120c3a02bc51109ae28fc0c2818101f602740da404f937229d43f7805714d615a4037804f0a1a29e40458a7500ae29ac027806f14de009c538809d14f2252428684110fde03d406e85e712d2218c2f28343090a0174371813d0e85017653c85cf0286027439083d70566138c28689b908221fbc1a480dd0bce25a44318121068602ac02e859a824329e451185cf07ae0acc271809d0286143428c80751242223c055854d07e503d653c8949111a13d206ec579111e1efa04ec2b30381015e535804f00ae1784538405794de29d4013804f00de26e43f78a7914d615a404e808b14de29d4013804f00de29ac0a18a7900ae0acc1eb82eb0e4200c2045c08b124621ec46685e50b5e172c19f80dd05d21dec3b989a91346193419d89c511f1027617781870ee1022e491856910c60272037c02706d629d4027802714de022c53c8a35147629ac3f785e7083e050c03788cd01ba112c07a8a7080df290415983d705d61c84037408b94f229bc53a8a6b009e009c5938a3514761fbc04b808b119a03742258a7101eb233443d89b90822288c2e785e906920fcc0db84b509261dcc49340dd94d609e42f48a70811729bc0138a4102860acc1eb82eb0e4201ba03ac5cf14461c841eb82b30d5a08ac1a1882307e61b8c3e3813d04f20d240da80ab00ba1532027c02706d601d40138a7514de29ac3b5808b009e009c537841f012d013e2de835106321ac40af85e70cd205444dc86b10ed615a41ce84b9064a0c340a1804f02b61bf2045ca4100eb009c1b58a6f028629d401380750116003453c887b09c60acc1eb82db013e13b4061c2df072e0c742af409d93721fbc3be857901ea160a045ca6f14ea009c03a8a6b013a29e4466887b0116179c30381e90f7e29c2045ca6f004e33e45f1856f197209d463582b50d0222cc53a8e630d462fec63f83f5007615f42528a6b00ea02740908de914f213a409281430e42384c73e835f09a23954045823704521d0c15480c307520ecc6cb82a111e2244c2c887df0b420a6c13e825d080639d440382570c8a18ac0fc84e3129e146434e82c10371030e0c2812a811729bc0138cf917c615bc65c827518d60ad434088b314ea398c3518bfb18fe0fd401d857d094a29ac03a809d024237a409285050a16050c3908e131cfa0d7c13584d11caa022c06e882d00d201741928353106a030c230883d08ee20e40ed8d97192623c4666845b052a244c0fc812c81bb29e4274887b1bd229bc0a180270e42384c5f1856f197209d415a8681116615f42528c7f06be2fec53a8e5502560a7c6cb88f1122616443ef85a1053609f412e84031cea201c12b86450c5607e453885a7102609b466680dc825b377c106835c82570f5c16d83ca824b050c390803082431a8c535812114f1045e0fd81fd12a503d63d7881c813b26e40a1826b0a2228ec51a84d7030a08ac53c809d03c60a9c3f28927013102760a1872100dd026653c83d705b613b42bd831d0fea29c2045c2a90642259203aca7914de009c0a182b307ae0bac3908a6b14ea01d40188e130d4601bc6358be318fe0fd44dc87ef1cc639f42718dd519f215bc65c8275056a1a04459857d06be09ac72a8a71199a288c1f484a5075a022c2f38adf0c0e1b5c22281e9105a1ab41928343087208841248d97061607d4671820480772f8c01d408b82860acc1eb82eb0e42138c1358e551972146404c806901160614416805d064a256204ccdd50ade09d463582b50d0222cc2be84a5075a1c841eb82b306be2fec16d87f300b206e46cb830b118207b2045c05107660162018c0310d5101d60a186a305660f5c175872100de26e43f784e304d622244cf85f30bde0a0c36986d70af21aa400087c707720efc0da8059072a24ec034805d064a01d432581b9063a0e841a2406f8a2228fc26b8031830a1bf2013ca7b14d6009c01885e114e100c653c8a75004e29ac0378a710062288c53987ef0ace2334208887b0bd222d416b88210fc101be53c8a6b14ea29cc013803100ae384c037850d1cfa29bc3f78ccd14e2) (q (ReplayFast.packedGroup 6 0x267a056ca7914e229ac02385ad0be602ae53d82830485011e53c8a7b008e0d7c593895d19f236045f1856f14de31fc0ec880106460d546cb8a7314ea13442c68e1314d629c448a836d116637541d6837d015a2fec055853b14dd02ae635844302361f241a38ddd015639f42868640815b29e453a8a7b008e075c53540978fee37546c58775012d02ae7318e55028a13a424e40478156143453d851114f229cc535804714de14ea023c0d3008e0e245118a70815729e467c8d8117c615bc5378c7f03b220041918355015639547098a7b14d629c448a86e501b222cc6ea8621075a29d41be80ad18d60fd40308bfb0c82046c3e483471cc637741af8e7d025101865398a6b14f60de407a8060815b05c411f40ab94e629ac53c8a7b14e21b945378099140e0aec288823e813f29cc3f789b10d12205431a4099831205c43bf40979b420a22044c3d904b612aa03ac60f0a0206da038c6130fde00a44dc85b312350186069887880bb29cc6718ce509aa15943a0865a80b715ac2e04059891e0e0a028cde906fd012635c8a6e80131c9c197400394f600060018a6b00021784538400394ea00040018a6f004e03940248a7114f221ec4a48a6b082217a407a8a230b9e22d4409834904f206dc1f9849b088a124c46c88d51402226445089af05ca10a41c285630a7200244b0404f895a18b2024c003000229d4537802714d6144402d86a900dd000e535800100061784538400380a2009c04e8a6f02861c8453c83d7000229ac53a804f08220acc2718a7101ea288c1a480030bce2b7c210880d0f7e012402c888f04f212041798438800732e45f1802706d631ac15a8cc1199a335c53c8a711446014453780e51cfa37540278d830ade124413a86810b0e33e44598621075a02740a187211bd20f5c0008a6b14ea0acc271835f1caa14647318061000603d4208834914f2173c1eb809d0566138c2f5836711120efc03a892101560b72001ce1300ba000c024801106e614c409580db0cd61b8c29a848903be0ff2030c09d00c229e45388a2311121f64371813d0e861aa2030c721006101762b78cb9092209d463582b50d02161c4598621075a04dc2c887df0b420a6c13e825d080639d440382570c8a0732028ca6f004e015a024c1430e861c84293403383e209b2003c3d70566138c04e80bb074a12e2000c001004e0daa000ca710092001c00085e700661bc42168a2314f10126538803314d629bc53a80270002001c53c80970d621dac378844f087601443a389690506093c3b0841b0aba01c43c189a900920b8a028c0010de2001c0198a79144610b2024ca79144621ec016878f14022a1c20484b5126625041e94033800e29bc1358001009e009c53a84e3056602741eb8a790066179c2b8814315be1084303872108721d0c0348521029a01245384033804e0f5c04e82b309c6013c53781430e420144013809d14de29ac53a804f0002001c0a1805d013a050c39083d70566138c1358033098202ec1da804305b501762718519056615c42098a7112d21d1c3588a7907ae09ac3b586f1144601740f4818500d224ec1418343038a0cc42e686c706b60fcc05586dd07fa0e2a02ec72107ae1bf416d87f3047a016402e81b880a3130405d80a505b60e2c03180530fc501263788a23101a25b40e2404380d20142019c0970d6220144d48a79111217d449c89050ae2104c4d18a71138a29e444489390de2288c30f87cd0f0605dc28a81310b9a20ec1274007948200060138a6f04d60004256825102e2135c02182490cce29c40f281e103c60aa4003860714f2174c01640078086053c256817104a2012427182db07ae10e402c8416800329d4030800112ce001c0f4828314e229e443d8a2308b217341f988a2800f018453c887b14de050c04c8a75004e001c1d483b3006629c400085e701320ecc01384470dc60edc1d4829f12ce25a40308a7910f629bc3518a6b011229d40278a23090a04c4289828304f2106c2ae89a9063a235446c88dd05420aa453584e31146226c45289770a3200b405281b90e3202b408e8009082614e418089608067199c0da84e30566027c06181be800f018453c887b015e29bc0a18027000e138c15982db07ae027c1cb88dd05be29d40198a6f0286009c349812a8067131c0df400794de050c0138721025500060308a7910f6022453a800103d2001c14f803314e1001e537800100c2022453a806903d2192c18e800714e1000600080d70c0d0006030808914f221ec53a800103d203fc14f803314e103fe537800100c2022453a806903d2192c18e800714e100ce53c859d0f7e200c3e38541113a04c2003ca7910f6288c2ce87bf07e6200c3e3889d0a810006030808914f203ec43d80af14de050c04c85050a161a8c53a826b009e009c06b8721036a000415480ff07520ecc1fb84470dc604041158229088a104c41a803308ba105c53881150422001c51181af0f39040618d824d08ba20d420984450d661efc53840ff804e29bc0a187210255035e044806114e229e407d887b14ea288c2ce81bf1146131a057ca6b00c2022453a8a7114f224e4402815503a60a0c44081010b3a035c3e386bc813301840138a7514de1aa40378a6f0d5208ac0c286a31cfa050c1af808900c22f8c2b78cb90922013c6c18cf906aa09d463582b50d02) (ReplayFast.packedGroup 6 0x16e6f4805b00b237cc16940998c8a01be3ef825700e1017e02f881b00dd01c640383c500e101d66cb846880e301c403a8464812f2254487819e812737a403740898ade0764537408594de24c40cc40759cea0e62038ce7d053501be2c7837e80cf0eb41bf405f8b1e164a02ec5551191016e4568dde80af139c4b783f080a3109c53d4049855a017a003c00714e500de52084d680631414044402b851a29ca014c2cb09f1009e3eb89330c75000e51e802a800329d40148003004e29ec2658000804f009c0728a6e805329c45378a6b14f200040188a7b0dce144401b87470bc600a43588617042629d201bca71004e0f5c53d80010dce00c42888a7905760acc511880d05f629d42b881ff012500c65f1856f14de31fc0ec8801006e2fec0248c6b14d60fd408d87ab064629e4000819106be395453d8a410dce398c0138a71199a0fbc275836d19ae0b2c6ea80311c26039473e8a751b2e13e402d83ad1b06036c3fb855101fa0dc40338096806329ec37385f5006200a43e64049804e29e4000819106d500c653d88890dce288c01886170376059a01bc00114d629e40698a70800329bc53d80010a2229d401b802709ae28fc037403794de29ec0008057004d000601b800114f6000c53c887b0caa29c201bc00114f20db453840318b5a02aa000ca7519f22f8c2b78a6f18fe07644008991116629ec01b8001050e009c0728e7d14f229c4159835f1caa0f5c6ea8a6b06d6138c04e814318d61c841fa80490bce259c0eb8bfb02361f2425283ad006229ec37288890b5a1b0c13c84270e1e07a438482db032d00c670980310a0a142c6668a711baa398c0138be314d6365c18588f100a215b407e87df1bba02ec259404994f61b94511838905762034446888f05f609e40ff84450826024a01bca71006e26cc53c8a7b12ba29d422286b30d5a0d0c2ce87bf100625bc269404793660ce201bc6a314dd00ae4a38036804f29ac5398a75008e29c453d8a790056009c0f28a6f00b601242b48a230ed201742f8875d0eaa1d7c30d89b902b204fc3f7874d046a0bdc068405d808e29ec5208a7514de29cc535802703ca00ac0238a7914e2016c53d80490c2e01c44b3898880b729ec5118a410fde26e435883bb07f61d1c4b486170bc600a403a404994de1842023ca7314ea13446cb8cf91b0200ac53884eb17c615bc666833306aa163453c805b14d61444286836d1baa0eb40248e13004e079433c8e551cfa142c2828a6f18fe0764400899111660df402880470fbe37741a387c900ba00ac53d8a2314ea29cc3f78a6b06f2218c1dd405d97f601745378be30ade31fc0ec8a6b0d0a22a405d84b080b729ec015805b1412009c53c887b10fd01864dc845480bb31ac1fa811a80b729cc535805b005631ac53c8cf9004e07945f18e6300ba1a8c537405d9cfa29bc63f83f500ba39541af8dd514e629d42688d971b022f8c2b78c6b056a200419183550b1a0eb40158a6b14e22644030804911662fec709837d02360c24094405d8cf2026426b405b90e229ba024ca7b111216b451f80ab0be6262a023ce6306be15b2015ca7914d6009c0f28003005629d45378a7b14e61ec45388a2303c608ec0f08a4112ba26c43f78875101a09bc02481470b6a0d9409987cf12ae02ba01dca7b008e13ea015c02714f629c4511800303ca00ac4448a7b147e257427d402b94ea29cc3f78003136200ec0138a7b164e28ec6c08cf917c615bc65c827514de31fc0ec86811166365c3fb849106aa188426889130a22384c6668cc119ae29c40f18a6b0d4609ac35488710b2e39f4042874318d619a44e18dd50ad20fd4731805d06fa137402883471bba01641af8421015a016c3218553114e324421983dd013e06b40f881b9082e00aa01dc02714f629c4511800303ca29cc4ae84fb111a223c53a87ef0afe29bc351402794f229ec01d80c30dce29ac3b48a4114e629bc53880cd0076009c53d8a4114ea16f453940cd8e8e25a44b38617036e09bc06680290ec1034e53d8a41091a0de435a86b70335030e5398a75004e29ec001895d007629042de40af8cfa0c62024c95d10c9009e2868027015e29ba013ca7b007629040248a7b004e00ec53c8a71144629cc535856914ea1b9c3b480c30be21d543f789b90c360dec0ac82f70e9a0bc4068c15d0a2d030e01d8049004e29c45378a7914f629cc5358a750dce185c03880d10506262205dcde9023e29e204bcbe3056a0fd44548cd71bd20dfc53c8a6b012e11442a8864505a20dc2057c26b02f90126537826b0eee0944535803b14e229ec53c86f114e629044ae831912e20aea01dca79007629d2023cb2509ed00ee5358047000629cc53d803b00921ec43f68a3f12ba267c2f78578809329bc351403b94e200ec2868048807729ec023800314e629e453a87b1137e25743f7803b0a22111435980dc807729ec5398047015e29d45378e63000625743f78597138a2f8c5358c7f11d209ac2b489bf023239f467c8d810ade32e4248835504ea31ac15a86811166188420a8dd5075a29e43d88e13198208fc153818504561d6c3f2844d02be19f4202837d00a237a4322825705aa0fe46f98ddd068e00ec4ce8bfb013e10dc21a888f0dea0f42057c53b14dd02b612b82d511760af428882cc808f29ec0238a7914e629ac53a80ad147e)))) (q (q (ReplayFast.packedGroup 6 0x2fc3ac80bf03ca143438b8a6e817f02fc538811714f5039616d80f680b729cc53a864309a2016a070c56b062102fe05f890311fe180430180dd824e29ea05fc6a314dd02ee0708519026902460bf86be811f29ec4ae811a811321ec53c4061800e212413b887118d500d61498a730d02202c04481df097a01845f2400794de29e453d8001000e1444520871714e204540f28b27006a29cc4dc82530e6e023c43d8507115622bc28d871a811f001c53d8a3f00020f6c053851114821c5c0f0884d192632440ed87d504a619cc06e81ad03621d0c3b782db0122023c30a838d0cd6138405f40358002001c2888a7b148200d4009800f002e1ccc3a18a6e806b001c05d8a7b148200041ef851101ca1a4c3b783c701ba0e0401a80f881cb001c53d8a410002144438b8a6e81bb061453740bb800e28fc53d40b5947e29ea059c20b0402139c0f284f6800f001c5374043808629ea019ca7b03ca010c01d40078066001c05980210dde29c40918a74816700cc53d81cb14ea169c538408594e60f7c0da8721008202ca019c0b514f6001c03e80dd0002094c05380d9010a29c453d811514f2173453a8a791112138c019408581760a0c0f482db01ee199c04240bb94f6000403e893f017629cc209839f005902ee2228a74816b29ec00080070d661ab41968a71022a02d44b3828301ca139c53c85cd14ea00ce49c8032816b29ec0008a71022a001c35686b3065a13ec0f28026800f001c53c404794f607942168043822e29c2003c00714e900b6129812f0aed001e00385e714f60374000802d10f61b64447888d019e09e42dd8a72805b29c40038a7b022a0884016400794e2001c53a802d94f604540008253102a324c64886d5016a29ec08a800100fa094c40a8c9319221b541ee829f129209ac08180a709c603640168043047a061416d86148087092c28585050086011c38a40b58176173c05a807d010a138c36c8032817729ec08a807d0002094c40a8c9319221b541ee826b020602ec042837506e60ecc08e40bb80fa094c40c8149014e138c1358a7b022a010c32c87150a16141402340b590f61712042c0a709c61c544ad84250a39011e21283fe8087138c36c82db008604b2016c07d04a6029c06c84e307b609ac6498c9103b61f5438b81310a1614140c2894505b60212013c6b1045604c2003ca7b000229c408a80070b9e138c01386d914ea252401940278002001c53d802712d2079453884e30faa324c64881db0daa2054023802d14f61f546498c9103b61b5440a804710f629c42e7811504a6029c1ed88af115602d42858505010a1a74377806b124a29cc4dc869702c2147a05ac8151926324436a894b0c7629d2019c12d02c600ca056c9490ca1021615881a7072d011e53885cf14f6045407b895b014e0f6c33382b10e2a07a434e83fd06861a9c1cd85150dda252a013ca7b14e204540f28001102a324c64886d503b61f5407d82bb101a139c05383db0b720e4405a869d0dde1a9c1cd86ed0c2a02ec3e28a74800f29ec538811503ca037400380dd14f625741af8e551cc610cc03e8685102a29c44498c7f19720a4c666880b015a31ac5fd88ef010a189c00482cb04d604541ee81370002384c6498c910daa37a4013823b19f212242528a750206375404c830a804f37a406e8a7b00fa1a146358c7f17f623bc219881514e2224c65c8293199a202c0428627001209ac08a81e103ca0f7409b8001015a324c64886d5008e21ec172802d0f1e280401381af021a29d2013cc9319221b543548a75102a000c013404794f625741af8e551cc6384c0008dd5005202641be893d0aed001e07d880d09f6223c446827914ea011c22284131372001a081c87b05ca18ec1f9829f020504ee4448a7a826b127c4ac40e5822a0392099c6f1022a13da098c253063503961a484f681bb03940008a7b14f2222436c825301e20374135412f814e0362072c0e514e9039e27d811b099d03965388a7901ae29ec08a850d102a324c64886d504d61a8c38e852f0002179c4bf898709ce094c07280dd14e60f8c096802103e21bbc17b863f01ce0a7c19e816481cf028407383e5098504b653c869d0396169c2e383f3014e0f6c2cc412b801a0054163412994820fea092ca790b9e233c3798514824329cc2d38690823f26ec0044103863a171c2068102823b1d0c45e411b94f6045c189407394f6045c27f406d80e601b410041198d6218043018283127e29cc0008a450de2045c406842d019d01f6005800080ef01dc03e4117944629e208aca2314f1044e33387990369044648b88d2820b0084011801d09c60502080c7610f060b9a07fca7318fe26e43f78089010a2f945fd84110bd20a0c5398569062e17a42bc40fd8016256c29582ab0ccd03de155895a81bb14341828303092a22da03ec07d0401036e08883e701d103660f088468197077c25e8652801332e448c800908d90316199832309d632e413a40a18142042c07140bf818a032c05f4099926e0262005c00b14dd035e4048803133626543df40d39cc639541af8807064d02fe05f8a8481a324dc3ba87df0c8a095c038ce6306be01c2037c8d70126225402c806e819b083c54240c3922e089a05dc3fd0a69027e0e880f7013e0d3a057c48910ee02aa056c293059102ae4dd89550bed027e0e881cf1071) (q (ReplayFast.packedGroup 6 0x29c08b8d9714ea33e403786b1000e094c5398d81114e26e43f7866d02520d4434689a90bce0434334855100aa0f6c0758ce319ca077c39384bd02c6098401787410436105c17b876d044a15d414582fe805301ec3468d8100ca1cbc2bb4009806231ac13b8ccd018a00e45f282b510022644021800b1972189c63f83f5001200a46cb8a75007e395401e8cf900de29cc6c084d100761fdc028403d8002029c01c825300ca00f4031809d12e500f66668031008629c40058cb918d600e45f28c7f07ea001c453800104a6375413b82b510022644313800900f60c2c06280291b2e23c4049803f09c6029c08b8a751caa29cc2688895007a016470982c507b601c40178a7900b604ec1ea855310721664467406f8002029c0328039019e1cbc16d40519c2600f201cc051010e00c46358277199a031400080070072002c0038051006231ac13b8a71010e09d466680c51b2e29d4021803f1caa33e404786b1028a29cc6c08bfb09a200ec10f8c7f1c261a0431388ef0b0e047c2c587f7007900e601c802d127a29ba01cc03118d609dc13a8d9714ea010c01f8e55000229cc6c084d106aa29bc63f858d10921a0445987f7007a384c1ed8063007200ec15b895b05d60efc32f405194e2021c6668d9714ea010c01f803118d600040288cf90d621dac0a280070016094c5fd821f014e138c313808f14e636044dc87ef0ad219b41a8831902be1a345378c7f0bce19a40a8826b11de018c10188a70cce08e42a8806903aa0874037405194de31fc6668a71006231ac13b8001000e21243138051005a24f2028c03118d609dc00388490002365c53a804314e636044dc87ef0ad21a34057848911de077c25e8bfb05ee104405884ef12b6187453c80f510fa0354028408f800200b449e8a6e810f002c65c407b98d60ad41fa819880df338c39381e7020500ee3fc803b0cd9019612980d880c700041b980f6808729bc00087d30a22213401b800104a6029c06c818501ca1d0a01fca75008604544d9844514de00dc53781610086045400089b3088a00fc0f081e3030a1d0c16d80f6808729bc0c480370d661ab40218033025a29e2021ca6f0002009a01fc0010a221c5a01ecdd51cc60d7c037403b824604340324031800200c401d80fc8063000412f80a7007600fc0a784e307b6256c38a80e905620304005817b00620804063808711b6002c271814f0002097c05380770356129c5378265150a1314238403b80c6000443e800b0a5600ec01e837302f229bc01b403b8a560794021803a80cb1e7c00c40638002002c29580a7007a07841ed837300620b6c0bc803f032e018c28887d3070200fc03282530016053c05384e30402021c03d82b110620e2c25381a704e101ee01f825311b5018e000800b014e0f6c29581e105b607a41b9860514f221f40f28a71022e1c94129814f09c60804031880d04420374086838f0b9a041403d82b7011e07cc10b8a750a8e1fbc1f98291044e0674347892905b212a2047c00104a6029c01f88da80f7000412980a709c60f6c01f847511b50196129800b029e029c271820100ee08540d584a70e7d018e000806300f605ac12f80a714e60fac025814f056616ac42084e304021c7c032820880f729cc031800104be012c4888a6e80c705ec000802d14e5006600c8a7480ab2fec2fe829680731fe4061401994f2006418f8a708033138c09d8a71011e1ac452388050002094c49c813b120a0bf4538800300f600640a48039148e04ec538811b02462014000811700c6094c49c890505fa245c0e3831501c60b842cc879b07e60b6c2e681e900a100e6539803910b6241c3c780bb135220440804019900a291c0008a71027601ec005806304a624e448282fd00aa291c09d8a71100a000403d806304a624e448282fd0072006442d873d014101565398917062a138c01780e300aa040a031c6b1100a24e4523813b120a0004129800b14e2053423181f3027624e44028a470006023c08b852f00f6138c0d180570a32207c5398413062a02f4036885305ee06cc2e3854514de1e0c264892d06ad00e652388050002094c00c89390276241417e809d019e0acc05384e306e60ef438f86b100c6059c016804111720cac074848108ea00e2031c73101c625cc3038063029211d439e40198002067c00c40df8136037a00cc3df003a006c00c841d014d067e129800083371d941a041998c4e02ba04ac0150129039e08b80e6806b31fc01a41138016044a016c00b005902860508a6a832f094c0744091860a0242047c7d3011d036600580d88323045c41741818fa61be20bfc1e30a45002603e8008818b0314538417d87be029c272411f9972047a097c7ef137204ba0bbc7390d3105d663f807d10b1002e005800082d7002c0004121824229ea044c08914f504a60948a7a8233046453d4133826629ea08bc11714f503fe07f8a7a81ab035453d4037806e29ea07ac0f514f5059e4cf8a7a82cb208c53d41638a7a29ea0b0c4cb14f505764378a7a82b7091c53d41598b4e29ea0aac97514f5051e2398a7a828b1d5c53d41418a6e29ea09ec7bb14f504de2438a7a826b1c8c53d412f86c229ea096c34314f5049e1a48a7a8247259c53d411d940229ea08ac95d14f504364b48a7a8207138c3a240fb8932266207cc3050b1102ee14e80ba817f) (ReplayFast.packedGroup 6 0x360028d81000600740058cb9000e3334538800d00561f4c3588c6b01fe31fc0ba80350c4e161c00b846d0c423334003800b197229c400680030fa61ac40158c6b000a29cc63f8017003a03fc313803508da00f41af811700b60c7c39289b90022398c72a80191c26005200bc8ef07ea00845fd401586fa0142006c00104d600146c08a730006007402d800b1972094c5388117199a33e4122866303ca1c944dc845f18fe05d401a8e5500c20d5445986270c420054000800514e600741358253048a07944dc80b5121a0004539825314e2045c014800c802b384c00780110eea00bc3ef80d30076095a008c00114e6094c4bc88af0019003e53989b9199a29c4244804503be12f423d400d8e6e0d62002ca79000224f41ef8a71003a016c12981170286029c16d817d00d6237420e83f3063a025430380488007000c53780010a1a017c3518373003218ba001c001000a007402d825314e2045c539850d14de061c135885d0d721ddc0ad8015002e0dcc1818019001a0f0c53a8a7902b20a7c01b8191130e25fc0088a71022e016c392811d00061e3c35d850d05ee003c4ab87650da2152409c86188023035c1108529016e14b2007c05b14e2045c392878f023a0d02006c001121a0722002c001003a00941708a6f000201a4135802d14e600140c78011001e07a40068a7100aa29d404886a30306013453c8159097e26e41428157006e016c538811701ba05b4358813d0e9604fa016c001031e161407780ed005a006428688c2805b0004129805d070225ac288850300fe127c1578066804b29e4537801d14ea000417a8a7300d209ac008800f03d2003402d8a71022e018c0ac87c5097e1f1c093841f060a1a8c0c1836f092e1fbc026841302da1e3c00186bb070e051c0cd813e803b000402d825314e2045c00480a7003a00b41708a7900a6044446986470c3a18342868a7501b201043da806503d203e40128a6f0d4609ac03186e9030206da032c00100121434021885d14dd018e02d8a71022e01ba020c00100121434021825314e2079418f805512d6003402040538012014c00c86a314dd015600081e5063e05da029c0010012018c078837506e61ce41c9840107ee00b417080a705f2094c27181130cf606e4029803714dd014e0008a7504a6138c053811300121ce428683db14de0004004816909c6029c02d8a71022e039c2f38861096e20fc15b871f00aa0e8c029812500c901be0b2879c80c70024039800100de29e401682e1003a002403140738a1a01ca037c00104a6029c06c806f001101ce000800900860c1442e8a6e80df000428887d3092a04ac2da4063817e0be40b38a74805b00b4031406780b629c408b8033044220d2032c00104a62a14087826701d200940834063800229e4053805b14e2045c1ed806303ca078427b84e7056216644ad82db03d229d41f985cd01b9018e031826b14dd0106004850d00860102031c001001214341ed825312d6092c00c818f031a010c0da82b105d5010600080a705b606d430a80f302fd00b63e9851100121ae453740138002004c00b81e102ed007600080a70012094c53983eb0a1a0bbc00e83af008200b400040418b0a0104064405f80020bd442e401d800229cc1f580a700c60004004801914e60bbc19b850d07d60ab400e836900be063c0c682db011619ac05c8401034e11fc15182670b7d017e00082ad00120cdc1f580a704a61a6402e805f03c2099c0d3866b07160b6c26d804101b62a12031c2e1032e0104016405f8002016c129824907021444019405d8a1209c41c0401d94e60074004405b80b60224004405b8002143443e805b01f2010c537800110b9016e09d8a78805700f401540438002004400b83030edd00660008019017e010a010c14517c90076010801d055e0afa02cc4af00af025c185805880ab02941d3404f86ee29aa025ccb90212027c02e403b807629e2022c07d197201ea01fcdd50816227c1ac402b8d621f4c01f800104be053c02a85e7008a105c027866909761314097818b14e600ac220804b07be026c26c84df021e03a2027c055007e011420b85e700be018c02a805b007e011420b85e7029e1f4c0048153037229c4027831f081e022402b84f680c7115c0a784e302e202a42ea405b807e011402a85e7029e1ac43e9805b00c606940c586690f2a054c0814063807e011420b80550bce053c3e980090882139c53c87e90a5e29c202fc11714e1016e01f8045082e01542f3814f0d6200240008195032610fc15b8063025e26e4334805f04be0f7c154805a80bf017c0b781eb0bb2195c1f0827a80c7064c0ca8a730bf200aa02fc2a5011a02040dc40458d620114097866902e2020a022c001008a007400d825f007e29cc25683df0056026c46d405b81be05ba02ac7d3001205545388117085900ae539804b0056053c12f816f02961f0c20b81b90c5a108c0424051801229e46f484e90131010e00c811914e100fe5378a750fa60004085800904a629c40a1831f022e0f6c03582f90052028c207804102f900f600487d3022a117c039403b89d205ca01cc77509e100c6084805e805f019c40d84f08053225c45784f680133334018803917ca29c40058cb90002029c6cb8c7f001200a4004803118d600e45f28c7f07ea333415a804314e2002c65c86270002))) (q (ReplayFast.packedGroup 5 0x16c5388a75000a19540a6800d032204cc2f384e708c6254c2208a730502104c3f78006801b00040058003029a094c00681e310310036000800b000629c402d826b04a6045c0068001000629c402d80050caa053408b800f000229d40028a7100b61954008800b000605341298237103100460008a7106e6000c0a6801f0036016c08b87170d5210ac0f2822103121c94273846302a6106440f808d0826132422b400f82620794110872509ce118c134400d8e8604c42ef81e500d21c94273835300ee029a003ca7902420b942b080210cad0016000800300b6094c53881170a221f4c09a8037109a07940c287430e4a139c22f814d08c6181c134400394ea29bc0008a71003a016c0068511000a29cc08b89b9002a1acc01381e5040e03740018be50e6a227401040038002000c0068511003a00540138047024629c408b805b03ca081c0028d8114e605d40058cb9199a00d42c3801719f222cc3108c7f01fe26e414086551caa1344003800f125e0d8c05588870032213c3d28553095e012c0188a791bd200ec27482c5002201c403a827e803300040068511002a1acc538811700b6009c0f280dd040e001453987ef003a24d400c402180b629c408b801987da29e2007c11d0d6629c408b805b01ba1e3c3568d8114e605d40058cb9199a00d42c388b30c4203fc3138c7f13720a0432a8e550fde001c0a085c90022384c00c8935070e38043608c6b001e0fd40688039114e37ac3ef80ad00e21e9412b855300b10066538811710a2214c1c285450366254427e4015800a3604539800302ea002c65c801d199a00d42c3801719f222cc3108a7100b60034288865506be31fc73189b9050239543f78117025e26a40ae8445138a04340108019002a29c40f281270a7631ac1764015840e005453989b90fde016c53881170ace1cd44108827113a14ca00ac04f02820044709801480330034288800514e2000c00e80ff002e33e4003800b197202ac66688a714e626e40ae812f00b61fbc08b8553004a049c2b0838700322084413803f0a6500865388ce319ca1d040104025800a3604539800302ea002c65c801d199a00d42c3801719f222cc31084d1110e12bc018800d0a2229c402d86551caa045c103802514e626e4008402580ea015c162807101c2190a00ccd8114e605d40058cb9199a00d42c388b30c42134444384af006229c402d86551caa01d402b82c500e203843214017800a29cc00181751b02002c65c801d199a00d42c38a7100b60034288865506be03fc3138c7f1cc626e472a8007003200ac35881331c2631ac008801708da188400a402194e629c426a84530195) (q (ReplayFast.packedGroup 2 0x1aec27d881f132a261c09b847d0f29001e002800900b629c408b800709ce1c9418f80130081001e000800507b6002c05380090006008c00f801b00b6094c538811700f207840f185b507260f242008007000a0024286804303c61ce401b8a6e800f00cc11080fb029a05a410c80cd01650016537800303e6) (ReplayFast.packedGroup 1 0x800300b6002c1298a71022e001400480a7000e02d4271807900da01dc0f280330442))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000000600000000000000400a0086040000860000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000000600000000000000400a0086040000860000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000000600000000000000400a0086040000860000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 54, 59, 78, 85, 86, 91, 101, 103, 114, 173, 174, 230, 235] 0x840000000000000600000000000000400a0086040000860000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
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
