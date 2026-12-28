import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a23344684d)) (.fork (leaf 0x1ca1d432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c629c51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3545a895)) (.fork (leaf 0x118a2f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e2844f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021f43a83d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61d439863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2744c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1a232462889) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(conC h 11 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 100 [98, 104, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be344678c7)) (.fork (leaf 0xde19c31847) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x10e1ed)) (.fork (leaf 0x1422744d895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e42c839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x420740c815)) (.fork (leaf 0x1822e45b899) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a895)) (.fork (leaf 0xde19c2782f) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca334648c5) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2ec5689d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x87)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb6d66234)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x107151) (leaf 0x19222424809)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e27c4780f) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xde19c27847)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822c448831) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb2d5e2ba)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [96, 72, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x10b139) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1be36c678cb)) (.fork (leaf 0x1ae33c638c3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1722dc53897) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xbbd702de)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635469893)) (.fork (leaf 0xda1942682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1c631461883) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21e434867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023846e8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x110a1f)) (.fork (leaf 0x1da2b44682d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239454869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb0d5a2b2)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc4c839) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10716f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22e454889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ca35462845) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xee1cc33863)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x5a034)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c5586b)) (.fork (leaf 0x1422644b889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xb8d6a236)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1bc34867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xda1341680d)) (.fork (leaf 0x1722dc5a899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235469895)) (.fork (leaf 0xde1ac3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1101f7)) (.fork (leaf 0x10f1a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c638a7)) (.fork (leaf 0x11318f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ca334628c3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe618c29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1722d452895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb4d62234)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be33c6384f)) (.fork (leaf 0xd219c32849) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43d875) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda19416825)) (.fork (leaf 0x1f22e45a839) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c63857)) (.fork (leaf 0xee1d439833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2744a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1ae31c61847) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1da3345688d)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc4b837) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xbdd742e6)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 99 [97, 107, 35] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca19422825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62744d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12620c09803)) (.fork (leaf 0x1ee2dc53837) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43284d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2023045f8a1) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc69873)) (.fork (leaf 0x17e2844f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021fc3d86f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5589b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61d439853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1da2b45282d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc738e3)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce19c23827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2844e895) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc54839) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a452889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ca354668c5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d639c718c3)) (.fork (leaf 0x13623445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd219c32863)) (.fork (leaf 0x1822f45a8ad) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x4f01e)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c658ab)) (.fork (leaf 0x117197) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb7d68236)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219c31847) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2d452825) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x10d18f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca324628c3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61b43584b) (leaf 0x123816))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xa213c2684b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10e1b1) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11a804)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de37c678c7)) (.fork (leaf 0xe21a433865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45a899) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c434831) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x19e31c61847) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0x12589a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4c821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44688b) (leaf 0x133836))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x79072)) (.fork (leaf 0x1722dc53837) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x125643274))) (.fork (.fork (leaf 0xd219422825) (leaf 0xbcd722e2)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 99 [97, 103, 35] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 3 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3344684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee19c2b837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e27c4888f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1a632c61883) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2844f81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xda19426845)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b454831) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2644b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb1d5c2b6)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822e45a899) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c43786d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12e25449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1ae33c648c7) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023c440871)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x5d03a)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb9d6c236)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1a433827) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3345686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e434859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc5a839) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c53867)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ca31461845) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61bc35863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d639471863)) (.fork (leaf 0x15226444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbe16c2b853)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x85)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb5d64234)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4d88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021f43d85d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1101b9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ce33c63847) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae35469853)) (.fork (leaf 0x1da1b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15629451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17a2d44e895)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11d88a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 99 [103, 115, 35] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da374668c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1762744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11620c05803)) (.fork (leaf 0x16e29c4b837) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b635469893)) (.fork (leaf 0xe21b42682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2023045f8b9) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21c434867) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2844f897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee35c63857)) (.fork (leaf 0xea1cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15a2944682d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1b232462889) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a2540e815)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622a452889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca354648c5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x20238440861)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x4e01c)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x114197) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11b806)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1a433863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de3a473867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1aa324628c3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b435863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xee19c2b847)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61cc29833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x138840))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb355f2bc)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4778ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1f61ec3985b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722d454839) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c434851) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ce33c638c3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822fc5d89f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x72064)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722844c889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xbc5712e0)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3746684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12222408809)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0x12689c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2444788b) (leaf 0x134838))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1c631c61883) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21a433849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023846c8d1)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20230440841)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de3b4758ab)) (.fork (leaf 0x10f195) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xb155b2b4)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 0 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2744681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xee15c1b817)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c668cb)) (.fork (leaf 0x19e324638c3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c718a3)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2d45683d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5b036)) (.fork (leaf 0x17e2e45b897) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb956b236)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1a433847) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43a839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea354698c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1181f7)) (.fork (leaf 0x1131a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c63867)) (.fork (leaf 0x11518f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x10815d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ca354628c3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5)) (.fork (leaf 0x17a2d452895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb5563234)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de33c6388f)) (.fork (leaf 0xd219c32829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021f43d86d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15a29416825)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61d439853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1ce35c678c7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744c821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2e45b837) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2744d893) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11d80a)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3346284d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e18d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c4e89b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021fc3783f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5589b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda13425845) (leaf 0x10ea1b)) (.fork (leaf 0x1da2f45682d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1378be))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1f63cc758e3)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1de37c688cf)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422744681d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1f22e45b899) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a224446889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1aa33462845) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ac3184b) (leaf 0x124898))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d639c718a3)) (.fork (leaf 0x15623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc32863)) (.fork (leaf 0x1822f45a89d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be36c6989b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x5702e)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb8569236)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c31827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43a869) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x11018f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1aa334628c3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec3686b) (leaf 0x123896))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba16c2684b)) (.fork (leaf 0x1822f45d89d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb4561234)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c6789f)) (.fork (leaf 0x10817b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d44c839) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce35c638c3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227c48821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2344580d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10c175) (leaf 0x12c828))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xbd5732e4)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x15222414809)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c634c61883) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xbe15c27847)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1622b448831) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb255d2b8)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45a839) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1ce33c648c7) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023e440879)) (.fork (leaf 0x17a2d44e83d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x6604c)) (.fork (leaf 0x17e2e45b837) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722644a889) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xba56d236)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e434839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xde13c1780f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de39c71867)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1aa334648c5) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61bc3584b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x132834))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb6565234)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d83d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde19c17827)) (.fork (leaf 0x1141b9) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1d239c728e3)) (.fork (leaf 0x1b232463889) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c629451883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da394628a5)) (.fork (leaf 0x15a2744680d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1161bf) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b846))) (.fork (.fork (leaf 0xea19422825) (leaf 0xbf57723a)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 27 1 3 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f2289c163084d141657a84f794c2292a27ac26d0d121abc34144cf83a22b9a266c72b096113063b28769160112d64258ba9109d12ce4b4896b04b512c642d885504bd12be3f58a2b108d12b61e284ec894b0f5c247c50909c11236491892d160111fe465847e890b24244808b0086430c841918258890708b4456847f919e097a23ec2a504b111ae5758509012a0842232c5c70b8a038422ec11108b7044c12e445795d6142c04c821088a729cc53084e888a31384226c31d06360962116caf1115208b4456444b85e60be412e44179f663f0a195c32b1bd910561958dea88270cac6f444058656379a200c32b1bc905de0bb8d0287f705dc68043f782ee33fa1f4c17719f90f760bb8cfa851f0a3c67a43bf851e33ca1dec28f19e10eee1478cee87730a3c67642918522335a1dbc29119a90ed61488cd2874b0a44668438d8522333a1c4c00b198d0e161818c6e86fb0c0c636437b860631aa1bcc30318d10dce14c8c4c85930b2461e436f859230ea170c2e1185d0c7e1708c2c852b307c18f829518210dae18f8c0c86af2b842c9433795ba1612199c09b075e040a196c31704b10cae6f080011bc50bb60e68ae6858f040c0128108855b2204578429792da25bc12d4293957627c2148cccb04da3332147cce919d605960b28ae6851b336459d8cda82ef33dc1388cf881e732dc65a8b35191503960728ca08017002c6588ca102ee002c1778303196203cc62f8c6f1902002c1818299196203cc6598c971932322c63e8c6d065631720bbcc73166503ce6508c551652315a005c32d01e60c0c63882ef18c60bb462982c9188605dc147829105260a5c146800b1f823efc5e9400b80162f82146c28d17dd0a5e1568bf885270a5c60342918526305a147c28f184d05de1638c3481e70c0c177829905920b846428c8718e631bc62f8c6118aa313c61e8c2f01e60a541488c0f1822302c5ff817717f903ce60f8c1901e50cb618182ef0532326c64e8c8b064e32046378c61065731346228b23188d0c9e6458c7316610c7e18f8bfb04c62ff218fc29117fd0c0e632826f18cd0bbe14c82ed18a10a66177830305320a541488c211846306c6078c1118162ffc0ba8bfc86070b8461842ef859230fa176c2ed05c20b1c61942ed85923102170cc29000630aa164cc3704ca30e2163c28f05323092147c293051e3052149c2970526301214bc2ad052e2fda156c2ad058e3efc7de8bd0858f002c5ef42ad851a2fb214cc28f052a304a147c293051e300a149c29705262fd214bc29705323ef47dd8bce8533002c5ee4297851a2faa14ac28f05223002147c293051e2fca149c293052a3eec7dc8bcc852b002c5ed4293851a2fa2148c28f17e20a441498fb71f6a2f22149c00b17ad0a461468be4851f0a3c1488fb91f6e2f2a148c00b17b10a3e5f3828d95be2f8a005cadb17a900260048b7300150a2e0048b7100150a260048b6f00150a1e0048b6d001509d60048b630015001e0048b4b001500160028b11000d09c60028b0f000d09be0028b0d000d000e0028b0b000d00060008b09000509b60008b07000509960008b050005098e0008b030005097e5708add15f9097656f8adb15f5096e56e8ae115f1096656d8adf15ed095e567800a84a72b2c00542519546002a127ca370015093651a800a849728cc00542499296002a120c945001508e64a1800a84631f24003422f8f8e001a116c7c3000d087e3c7800284371e24001420f8f06002a103c6a9000d0816352800684031a0400141fd8bee001a0fbc5f1000d07c62f78006839717b400341c38bce001a0e0c5b1000506e62d78002836f16ac00341b18b52001a0d0c5a7000d06762d18006832b168400341918b3e001a0c7c59d000d06362b5800282f315a400141778aca000a0bac563000505ce0038561000905c6003855f000905be003855b000905b60038559000905ae0038557000905a600185550001059e00185530001054e001855100010546001854f0001053e001854d00010526001854b000105062a38008827f1514004413d8a82002209dc53f001104e62908008826f147c00441358a3a0022099c51b001104c628b8008824b12d4004412389660022090c4b10011047e2578008823712b40044101877e002207fc3bb001103ee1dc800881f30edc00440f78532001207ac297000903be14a800481d70a4c00240d385220012066c28f00090326146800481670a2c00240b185120012057c287000902b612f80008157096c00040a984ae0002053c2510011029612780088147093400440a18496002204fc1790009021e0bb8004810b05d4002408382e6001203ec171000901ee0b7800480f305b4002407782d2001203ac167000901ce0a0800080df04e4000406d826e0002035c135000101a6059800480cf02c40024065815e0012031c0ad00090186055800480bf02a4002405d814e0012027c0a50009012e0518004808f0284002404580f6000201ec079000100ce03a8000805f01bc002402d80da0012015c06b000900a60318004804f0184002402580be0012011c02d000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2bd2270c4e115e913ae2758af48cf71c3c57546798e162baa33bc6e115d119d636f8ae88ce31b94574466f8e1a2baa336c0070f0d19ae00087908cd30a1c51c466785122a92002c0050f99150e14585428bf309bc2fc4665915e2bc2331c8ab15e1198600082608cbf22b4578427584ea253232ec81b15dd196e40c8aee8cb309b40a143c184ea0f0232ac26500fd0b3e1678aee8ca7098c01841d383a62b9a328c2cd15dd193e138817a8c9b0a1c25b41cf839e2b9a038c00300e1192e1368682842b08545754217842e2baa109c21315d5095600382548433086457542d585aa2bba168c2d115dd19264098aee8c8f0a2c5664645902e2bba321ca4d15e919065288af48013002456b463f8e9e2bb231dc6dd15d115265278af48a7b292c57a44e389c62bd2222c0090a910ed621f844515fd0dee57587170a790b861da82e1197e32dc65a811885c318fc1bd863b05c2324463b83790b9a176c1b7831f0bd20dac6048b17181518fe1bd8c8b191e0b8431dcc7301790ac615882b704b118e657a8a870b4d18de2868163052118d606280c304b118ce573818902ba0bb2318cae702ae076c0eb4533847e014c08143d187a20962014c02f005214ca317c9f9175e27c22f4c5e9183913ce2798f868c5b13cc7c2437b86f632aa2edc5db189117362e68c588c572bbc01f802f05a118a6575809b047e0842313cae90b86188a312c81515dd188e57487190dc118865018a0d0a7d18664ff8a050a7d0e4e578838f07262bbc3d288b085f7394c17d8e548c1b362c38e8d8c8c133a944688ea68c0b0b1c12e45fd95de0b3c06682d08bf7001412e45f79b8e091c6e245f59b32366c6c58d8d1afe2d246bb45f39ca6217472a45f191ae2c022f7c70915d5035e06c8b2d01ad0b5e141843085a7058c217406d95de0b5c58a82d280d701b403582ec8bdb28242da45eb95d22bd452786ed0dc1171e57785c3123a168e25885c704bd07560ea8ae6891f23344648b008713123c57a437d84d210e4206437381c22c5406e43278a1a0842181c49d030211ba123c24715cd0bbe35b86b904b50a661e6847708110a4625085a2851f2bbc3e98a0710350a3657486e5172e1b820bbcae914be1a3436e407380e602b412c40e595d61a7c38b870a81c7220c43f825a818f041c593810c80170a342f58177051e0b24673829106fa0dcc005829905de0c0c6638cb5199231cc19380e318e632d462280c681c7313463080e518e632d462a80e281cb31bc62e8c6d1906325c0728cac86e70dcc63e838901e6324a1bec38901e60df464b8caf001633222f5c5d91a210a366918d210bd60a3468945eb8592338c1df83fb076f176468742c9876e17ac1bd8caf05920df464c45eb998a0dec6548ca1198632dc59b8cb486f70b2464a8c93064e0b8614a8c7885930a541b98c7e852b0dec2f585ed05920b842f482948bdb176c62545eb8b9a316a2f4cc1900b6306a2f3cdd3000e37522f2ce0d000a383a2f1ce1b0fe238722f0cee107663b7a2b5cf5709163d62279c56b1f0613cc7c0456b8ad62bd22efcfa305163e921c2cfab00123eb21bec37319060e142e682ef18bd0dce1be85df0bb60dca2efc5cd18b9176e6228ae90a32311a2eccd0515da1aec68345d79c020a146ff421184222baa2e9cae914be174634986dc8b9f2b9c0ef804d099d173662a809d18ad07467268e611cc6394c72a8e4716b638fa0e6cae7039a01dc0e845cb84be09bc12e45c984fa0ac413045c78f3e206a2e0c919122a2c022dfc7190e2e12c22dcc001054616e22d8c85f0b6116ee5538a0d13e516e613382608b6f2ba43498ae914be1dac37145b593f22ecc4f945b38dc62ba22d8c86504bd16be3e98a0713ed0c2e185885d15dd110e79a84431e6d16b62d6872d0a7516b63988735096116ae186830504b916a67528ea711be2bc22d3caf514922ee4528432d86260cb2273c4e715e9169657a8a8512c62922059c33901660cfa2d1c283084d16864ac895b04b5167e3ad875f0082036a2cec7e30fd2096a02dc05b15cd0f9e21c843b04b90f961f383e504b1166e438887304bd166622582d08b2722a4578459195da1d3c328458791b6238412f4585972223f21e5c3c507960a4c57a448b8916284457745838876052c20645818876052c207457f84f610e42bbc431167e10aa2b9c92512622c022b8c00508b9132e57584df0996084228fc8970a3d15be544851515d515b63eb825a8ad73e047c18a6315e115a64b3896504b5159e69f8d528acb22c4578453f94f214fa2b1cae703ae2cfc26745618d161a0a2afcf6b050e3db22aecf351e6e26e44dd825e8ab708fc086455984be1e7c4584557964a041a2aace771d19154e77682751ddd152e7c6854a8aa30f5c270454f8e222baa2a6caed0c1515062a08f968a9715047ca45479e6a10f479b454595de204c5d588108a833e441448f928a7f2a0c58041d783ae2b9a29ec71115d514ee42b885916010a861508aee8a7329dc5408b008a67058c24c81d88a5f21245d588468a532bb455e86b30e9d120e2418af0885b10b45a9842e8a47223449588fc8a432bac54387088a3f225412d451d8fa627d228dcac30fb627d2272c4e515e90a863e7879710250a6e150829b04b114662e38af08a2f102420880830872097228acae702c61264176447d8556) (ReplayFast.packedGroup 6 0x1246248846e8f8f2bac28681630c511e365398af0818312d43c640bf817e030412c47c584d62bc224dc49b093a211a049caeb0126084c3e1c06500c2037a3e0ca2513fe27ea3dfcaef08f601041674217842a2cf410b47b983f607e43a9469f8d3e19ea3d7ca2d00111ea65128a0113f51e9e0ed830c835f06a459c81ae8f4317f43b481a8830b061412c47958f2a1eac335479d874e02ec1c346b18d621ab412d43c987920f1c12c43e392e20f8c57a479182be19623c7c17d0cb11e360b1850d0c6e213c42582850946109a3c5c2d1169a0b523c4caf10b7a29bc3a445618d5a15823a4caf10f4a1d223c3c25f09621ebc42847858d2219d23c1c95312aa096a3c0c7990cd5168e2d18aee8eff1e5c34b43d192a60f423bec6b3141227f21e8c79b0d2d0f3e1e783d08ef700d4060817f0ca51de614086608ee72bd428584e10edf07ec0fc82588edb057432c43e187c20f7c12c476b834a2d040d3476983b6077c12e47678d66283c2da4763807e077c0d545ed8d6617b23b0caf514ba255c29e4757806e062c329475385720aec12c475192be258412d474f8f6219aa3a6c90d15e109ae13587a715dd1d2e75a8e991cf63a123a4caf1120e164a2edcf390bb51d067888f2a8e7f3c4479244139e023b54209473d9d563afa39dc5d71d351b8e7408e9a8dab3a0474a46d39cb239ba364c3791c851afe7178e428bcf38bc72445e38bce178a35ecd911b491aee6c88daa8d6b165c6bd46af9aca35ea355cd651b0115ae2b58d52871b0e3469846a99a2e34c2353c38d1a551a9668b8d2a8bc3178435286d51e0517862f08f128d4b1a8c20986d31dad1a8e2fb86c91d8117de2f286bf1d5917962eb86bd1d2d175e2eb86bb1d05175e20086b51ce110061de85f71cb50ef61bc85e51c890de62eb8379077a10046fb45d78bae38c21bcc5df06f21abc6de45df8bb21aac6d345d98b961aa46c945cb8b2e1a9c6be45978b2e1a946b345978ad61a8c6aa456b87ba17646a043dd871a0f74696438d87720e3468c4031801e00341318055053600c2186c30d10c621b418285ca85171da41458919143629b4566455f9592165a255cac7144112a625584a8862312ac1884295852a1b8a1b5c295194a0dac2ef8cbc87730a541dc856b194d13ce2af84f28dbf157c36f46db8db61b7a39ccf331e8d1cd67988f468e633ccc7a2472d9e623d12395cf091e3d1c9e7848f1c8e473b2c2e647219d463ae238fcea11d711c467518eb68e1f3a8475b470d9cee3a3a385ce791d191c267278e648e0f394473247059c9e399a381ce511ccd1bfe2028e3a865736c419546fd9b660caa37ccd891b391bde6c38d9c8deb36246cf46f19ab635c2375cd5d1ae5002e0058d4c8dcb002c6a546e3994a0ee214ac6e3052a31ea371cc7719210e167cd838487f73e641c243bf9f363e7a1dbcf991f3d0b261648d3486df0b24699400b8592002c69b42e186de346a164c6e3076e0fec1df82e105923392371c36f1a3d1b861b78d1c870b3e741c245419f1e1502279cf7f09e51b7e7be84f28c5b3dec31646dd9ef218b22afcf550abd1b6e7a9855e8bd33d442f446d99e9e17a22edcf4d0bb51b5e7a585da8bc31b5477f45cd9dba173220acedb0829154e76c85530bc23b9a2a9c5531de91b5636986d51da6178477146d58aa63bc2369cebd0d933aa435fce930d7b39fc35dce6d0d6b395c2fbce410bcb175c71644059bfa10121fbcdfb07ed0fa66fc83e88bc737d41de45d78802178c2f28df30bae380a2f2c5e51c21178e2f18e1e8657370c19543bb9b820eea1d2cdbf0749179e6dd837888031abc20085e71b7217dc6e445e78bce375a357cda30d57363c354cd790d4f358c352cd510d4734f42eccd2907bb0e3468a43b999760daa1c6c5df0bb20f741dc8cdd19720e322ecc5d91a11177e651856b98ee323218fcc0b063d105e604831e870b105c1c285df1f510e161c28fb0882f105c2b585df1f4d15ae1c28fae8abf157c7b4856b1ebd157e2af8f728bd317a47b3856b1eb917a62af8f708bb7176c7b2856b1eb5176e2af8f6e8b9b17342f08eea8b9b154c77c4415882a178477444158aa63bda209c4130bc23b92209c5531de5101620284130bae382a209c5e51c3110162f18e2687ef0fdc20285d71c1110162f28e1687ef178c71243e987d20fdc2eb8e0687ef179470a43e98bc6388a1dec3bd07d2175c70243e98bca384a1dec5e31c410cae19583bd0bee37421dec5e71bbd0eee20a83bb0bee373a1ddc5e71bb90e9620983a50bee37321d2c5e71bb50de620283790bee372a1bcc5e71bb10dbe1b783f705c233841de436f8bb234321b5c36b07d20eec1d28cde86d71764685431f86f217342ed836f063e0dac2f446958d2a2ba234dc9610d1a192a34cced11d9e243457842cd95de010406d80d9059a2c842d5445195ea141c228414384da06240ae81428be33a9475385a90be11a5e00087e10f661e42345c28b154e2b3216bc50705ad172600085c88d0709b41e48147028501fe13280b7012a01fa2b0c26d0ac112de132809900fd09860008267078e0982252ca8515122a2c2898aea8927129457a443f89260a1c21f82fd096d1a0619f8b53068119fe1a18b27067919f657486e517021b8a0bdc271087605640ed814b02f5155e2ab810a816b09bc05a44e989d2))) (q (ReplayFast.packedGroup 6 0x7cc0fa8afe937b025c32a49bb816e02e412c462b8bfa18ac12e49b99d663d047638f2d082a26de49d8f18936b0a0c33f49b38eba284c32349b18932109a4d7c499085d26b6013825c933b187430d825a820b040c59681048f2306243c8499995da18724cbca8914a52656142867e8f6b1f8433587b10f6a19fa4c8c09b067d261e23d8986931b2984529498b950e294a4c4c003069e09724c3c041034d1666577829f0b3109ae3cb826b05322bba4a5c4d109ae051c4a5818915cd252e4a58658930b057c213498394c218ea4bdc04d04b925e63db866a842b2bac10c8b2504291f5e57381d31636075230fc61f022603723c0c7d70f0125de50789fc92e71d6c30f81130ebd25c611f82ec92c32a14529475f8ebe00ec06d495f829a06aa4aec7590ebe06a24a9c949058e02cc12e49519c7e397472f894d8be638ac35f494b82be2b9a117c65d034208bc12f494982220244084449181b2017c06d447188e212424a3c09b067125160d3807b0351250e08a811715fd23de07b825c91870ee430a42d595de19445ac82d4814b1d341d9835b11f9028605280a1099d1fce138825e80ef109c21880770fe5203e31f8b908ffb1ff446146998ffa1a6447b8e631cea397440742e191ea349c5738d13115e0b846978d4290cb1ff443247f58ffa1fd2391c6990e45104e47b86990825176e3fe85da8daf1ff436b45e191ea23dc34c831f10a6178479545538d32154a370c8f50dc1178e42985e286f323d4429831f06f239221f4c85307d1176647a831f0bb236aa1fbc85307ed1bfe42986fe86df23d41b7494191ea0b821c6c31f11ea0e32164c8f50591175e18f885311ea175c74a43bd91ea214c18f83bc8d930c7c47a88530d911ad647a831f0d69172e47a831f0b95179618f885311ea1792200c31f11ea214c2008e6e8d4f0c7c47a86a68bbf23d418f85de927f0c7c47a85d91b4915ae47a831f0ad50f7647a831f07b90ee647a831f077103ce47a831f01e5165e47a831f0b2e3602378c00b0de11bae00586ea8e7723d4429831f0e751b6e3fe86da89e71ff427946df8ffa1b7a2f4c7fd0bd11b663fe86d88e5723dc395472791ee1c9a20ac6990829173634c8ecd0b9924f647b8f04927723dc783493584d62bc2303c6030c0e0a5a497c259065a24b614083389253058c10c49278bea357c6b4492393fe281458047338e6e1ccc12f40dd81be2c4c06e49218f6621f2331c6631742197a48fc8871112096a48ec49902be0bb248cc0bb0211075e0e78b4303ad245e729830d1ca90d461a4835115fd245628c8ae892270a8c15482588ce732dc3398cb492232bac28681630425242e18f88f51a4e15aa482c16303a9240e17d8e471c5238ca47fc7fd1e5e230439c86df0db223ee2a086dd0a9623ca47cc2ef13e11b9650389fa801723d4372800b115e3492005c36f001523de77d83e31df923d666c814d19b51ff63fe8ae690a7214c57848f39f420e12478c427085605043f448ed892e11ba251c4a3093227d2474ca8712c6294a471c4a3093227ea30accb7023232d2308c6110c2a096a27ac25b0ad21a8427a405580aa237246fcabb12ae294a46ec0350ca520f657a8a89107921be577886f1402197246cc8d316fa1e1246ac49908dd1e1657487170f09234e57487170d2216ca345ca0b0d15081631d82050ced234613f8660811b023440d48cd89de13b2434c427085e09ec043825c901f39cc7458e9d101d196e32d865c90b72bbc42d886891971424276408b8116206a464c47115fd2316530867691873cbc39c87f51183151c7a047938f2619aa45fcf291e7907ae69c81eb1a7522ee0ac843b08591c966c587251b1922d657487190b860a521b5c7e90aed0a565748675172619da079c29501e60daa2bec3f9085d105e021857d01b10c7e20b8043063d1b3669c86cd1a7522c64f689e90a7922be69c81e31a7522b675283551d4d22ae12e8769007606ba454c2751601144628885091079229e2158b51085d22861db83fa9137143c283883c913335846b44897821602cc22e41c38386153a3fbc96d10f91ca66c587291b19161e75285871d4d072e3fb85928387072c0e1865e83e307f40f8865e8c9b12043264893941e27ca3b2cae90d1e1d942d941f78aca07dc2c948918502109a43ec7970cd521ee2518ae689ff13fc21b842a90e70ad41578258816b023c05a487190962e9c426486995de15ec50e862490cf01340e748659e42151c3968f2d1e821fd242bc00104b1214e6f7826b1be11fa621b87e890931e944c748459b161ccc6c6484388ba036a41ec549178e190a407c7210e961c8c7638727082a203a40fc715103d196e5bc865a8d3f2bac38b869e851f2bbc3d2828e8f7b16f412d44af8a32171406c412f8f7a12ba094ccb7196a04a4097825c90630a042bb41e983d2193240fc71b1601206e040865490333acc763481780ae1dea08fc11f15fd2056258825f10271eb4428481194062834580480f8e5a3c1c3fa88059e323cb47a048018f7628ac42847fd9ec2128c7b147f58db61b642a086dd076e152c1fd47f3876a09723f5ca0b16011fa621a8afe8f331ec43cc89590cd51f5638c825e8c8b046433646258c4a2e8432247cd886a125421747cb95de281c2acc7a5034319240d0865c89072bc4241847f0b8615623e4c4790605) (q (ReplayFast.packedGroup 6 0xb44f243ad875a11120aac155028a19625aacaef091219425a9caf511022a2a5a8ca1b1c7d2d3e7c4850f1f151bae6a78d590dd52d2e6c285f496931c741158aea9687060c573476d828e1db2493caeb1aee360c493467395ea19cc270402b805609723f3c9b71e59061e3f087e704b506160c38184967b1afc59dc6bd0bc52cde6c582271b190f765988ca10c2a0f7259ac25b111e19aa599c50b0c510ee659883b911852cc663980bc95cb35ac6bf8ae4965f24f472547df8fb21f7c12d4b2d84b2026419c467396ce139a1dcc3b901e619cc6504b2b95e2241c2b2498587c20a0c4c2464b8d6e192a594c50d01360cec142827b05061174594884c8fe70d3c46d87f29653016c08549478a1a251a592ce530b563952591ce6103a2394c72a886d1c66218c4df8b21874a36546d44a9d9ca6188e2248e54810b021412e45538bce0bea102c623040905860b08682880b2ad42a988f510a60c7c2fb8ec4874b2ad41d243bb956a1012195cab50dea36141958d990dfe36b438483bb0aaa24f43878e4b0e4639843968e75153a1fd22f1cab50bc52c7e55a83ba8dfb2ad437e4b1d956a0caa1decab507791b2655a86c888032ad42004b1980b62132421c94510851fce3f9825c962f09cc3304b15945627ea588c33f067a0ecc1428850818b03140298652961f0a0c16b8079084d2c3622684e4961722344cb4b0982c610ca583c34300ba0ce2402c5070a1e1902385ce331c9a07443818e750e163a243878e9d0e463acc3968a69100a1fd227bcaf5110213da582c95b14b523ce7428e9f0e421c8c39686db0a8223cc2a586dd0db23d0479689b714d22c0e759874b0c123a4244ccd990bea183444c4afd92b617b257dcae90b7e19f257cc059018d2bde00183e695e72bbc25885a30af60f1a4bac48b12ea0f8c20447338e662ba2367cd390d9e34ea436ce5310da3952572cd971abe1aba571c9070fa21612570c41f1e412b7e0a6840895bb2ba42de863a95b71d3448387be95b301e42184497892e10ca56bc29908ee020c2084ad5846e18ea569cabf13152b460b189b0959f21ec5158aa6959b023c51b4acb846e18fa564c6a10c9529262458489149227ca563c61b05dd2b1655d87e50a452b0e2508aa69573026c1d383388f4f2bd44ab8abb0f4d2ade5758a7b0e3619e255acdb7046e36d2164c2c91a4e34ba559ce6b1cd222145784aad95d229842e2814d0eb618ea2c7c7b10b1e096a1c3c38707220e2c57f4aab95de11dc13382ce954f14242894055830e0152309c60f0c26096a552c1e103ba2bfa551cb010e36299c33b4aa193f62e744f842c7874e0b1a54fc29109420a0c5b28428953b3a247a08e9d1e5a3acc53489b69537344c3548d431a8a22bc69286a495332bc4486865e840b081412f4a979d5e3ac43048e910da9299648f8a2e92773cf42f447a791021caa17dce5d05f62542395ca5d0a791be653286668deb1be437a8d8b1b1a360c6bb8b491ae91c9e3f789f28d2b183c30982968d231a4c34a86910f4e06aa302c32d074e02cc30245cd8b9a1caa1f4c5cd0e4d0e961d283e886df0dbc6a342c985923522395c93b0e5529ce49d8f1a8d47154c7558ec4880b104c429831f11ea1a8a1fbc3f710a6101471e4a5587ee38e249ec3f71c6d154e2a9893c882b3b2420a48d180262342517c167145d1f160b4896d0b3a1f1433540b5803e02d2520c88114e51ede0b387b68ce319c4574492190f22952135c79b04d5203e4078aec8ebf1d6c3af4055817201523e7c7cf124124760c4891c91b3236457447f78fb21fda3ccc7d90f311dfe43f877e8eaf0aac3ab42d38a120b4a27ac16909e91e460298a408893218c2d5886d0fe5110e79a8f3708861122331c3db0f2118963318af083af075c57343c78c4a2bba189c3c706260a042dc4a958d121ab4325478b8f162bba1e8c87f07a11aa637086a8951f023c0844a8d8fde1fb412d4a8b94c21522540c3d907b6096253bc66104b129ce55f898c94e31e945774a699d8e1052282caf512de1412468c3e111a1298e2408435082120f657a887914c220f252bc87914ad296e346864a8f6f054443b87b7145d2966536864694af0a5c52a46718d0a1c5c3384a5594c2265a528c4f504b50f4e1e983d504b1293e1d4838689eb054c0a784f4949b1ac44074a4b82122c6c08547238e461c9a524c7db15dd290605c817f11b90c2e510830b15fd28e61ee856b0ace22bc6924a3782122c740864a359d5e28ce49e8ec30aa5085e10b8aea946329a432348199d3a206420a430b9ca60c2c72a4a2f8b4228a63cd866a944339547298309143b17cc5774a1b9ca62d6c72a473d8e7a104a50cc3af00b2042a50bcf1711fd28464428af08fbb1fb4177456d8fba15b2274caf509c62d7c27449ff8c3a186c2b448139256204a4fccac515d9259e35b896713e127b63e9848b13f51e363c68ae893d710ec0ad88a6824f1fa4093812d07cd2796077825c93c72bac6ba860d13b335fc6ca48c39916230a402c93b100927564838aee93a723f45c549d1852e1fb433540b588ba02d24e5c427019210ba447c88b111e096a4e4caed04b6186a4e3c115022e0ed422e48c988ea23222facd9b0bea35d46bf49c587b21de2394c7250e52097a224c44915fd26fe6c587331b192586259896083eb2bbc23b859883e7) (ReplayFast.packedGroup 6 0x19ca622c60d1aed07264fd87a91416207a068caeb047e026c05e80a501a22f540e484ca9887362c6c68b9d844e2e722c4c17d0b11310611f810280e71dcc0fd8072987f1adc1e8899c987b026c11f81048bf738fc723422b9b1636344df822b044e17ea61dc03301b130e653489b711fd30de3f28bc0986b2b043f28bc097c32ba44a78be097c707745f14c3394e63cb21abc05b06ad2d9e11b863a880f10345b384069663394c72a886d1661154e715855315dd30c64c48eae985f052c08f4c2d95ce349c45785ca9827344c5738d27115e304a615cb9314362542614ce470665309e3b48aa5073a2c1a612ca070fb6186c30e8c238b421c2a4fbc3a713ed30867528ea706a70d2c1a98afe983f106c20c843b11ed10861d384208fe736b458f435586aa1fca210c507084230541f04c1d95de01045e3492d8a0e0964226892c983719fc4f2cb07005f00bc4f24c199a862e2a16dc2db059d2f064fa8bc113e12cb61968b2c8e572bd44ab872a982f262439e4c15863a27da468c44d11a20962199ce5d17250bae11f833285b70b6c32842e785ce0bac0364c138d4a159a608c3b306e216125cfc043008219220f9cea51d4e2e6c1a9834b03e527de04b83388e1727dc5cf89fa8b5f1f4c2d7469982ba18a2311ce4b0e0615547158e911c661c2c7238ea51d4e1a644708e531c961c0c2aa8e2b15de3a44719870b1c8e22b431186988feb3a4448b89891cc21c3c5c487231d121cb474e87f4981f159c6b549758c5e25d44fa4c0d8dca27ec24584089817159c3574c099e52152c79e86d70c59301e7528ea7115a1fca602c6d7180718b42a54b3d967a1b4a600c6bd0bc61afc54e86d28fe723843f949b98d5e2cea3fac9b90fe92ffe4db8f7717e92ff67488e8b17ed2fee52e8a5297f336a41d248f786862c1c47b4bf79d3a1c843a5872314d21cb44db8bf59e5a3d045f9c6d911f52fc604d853284fb09f4330413589f604d41a14ba7960e112a1b2c365059d177e2ef85e28187030c04b81028b5f253c2d78a2b173e1b922d7ca2b0b5d205623f881504be12c45d3879f00092fbe24c8ae697db1d345e94beb8c4e097a4e2c31b1389204e431881297d33a1c74c8e7b152d2f9e04d823f0a16292c4a98115022e052c50b840881a3026c11f850b1496254c06880cf12892f962778a17154a2f8e11981a885131d543ae895d16020a245524be18c360f44177899d17bf1a8452d4bdd8122292a3abc05301721d5a4c5c94f157a262a4bbc963157a25da5edc9650f9d2dee33b8675046e2dea4bbc6b312ed2f6611e81068b1307e43b6455f8abe16225ebc4c3089a01bc20445c98b920962474ca6111d100de000899c806300dc018498b94ba262a5eac09b02092f4e49587e50b092f463ac8ae894db29b45338b00979f258c55e8a851319070e38c81c2979b1afc3694bcb8f2e25e258ccb19018d2f260bc8568978f2bbc1c782ce977f2aec27b4bbb95ea298429e4bb98fb627f22e8cae914de17425a4cd8b169236325d8c31f0bca3a44304873c8f571eac3c9479d862a0e3c3ce49778fa625da5bec411081a1e345be4baf95d229bc349863a975b16743a74bab896220722bcc57910391d3e3cd89590e9d2e963cd874e92771cb44db893a974717a447d4ba18e461cb25cecb4904b92e6e456825d17333a941a78ea69273281c3e989fc801324e4004493b9e5a3c547a08f29127623ea4c4cea51d4e22b44c48586919b09bc12f422d845a08120f8c22d03e2097a27ec4fd11992e5e36486d296f705340d64b4f909a2dec4284b3190c6097a55acaf509de13e42754ab39cf60c7a430c7190e2e207c430825e8b9311342e445e18bc23cf251cc6df1e7a15042f488a10dbb1b742a54a1789de13c457f48f58f1a29bc20448f389e22a92461cb3111851c2e5598b4f0e1521965a788f290a72d3c53988648bef353c5988a3888272d3c50b44059566353c598840487772acc5988d4f07750c7e5598b311a9e2ad42098853063e23d42fb8ebe86572acc5a7832a8ffb2d3c3fe48ff969e23fa34ccab3169e1a62485cd4f1662242a5cacb4f10c91fd65a787f48bc32acc6a78b31156a1782369cab30da50de66a78b31156a0de22eccb311a9e1762386cab30e1915565598554871b2cc41c645d795662cc46a78ab50bad0ef65988d4f07791b265988d4f0d911ad65988d4f0d69172e5988d4f0b9517965598d4f16622ad42f246a796621a9a2efcb311a9e177a49fcb311a9e24fa2b5cb311a9e15aa079cb3101e5159e6a785668b2f353c59885968de3353c378400b9a9e002c6ad8d728e772acc6a78b31156a1cea2a0cb4f0a81152e5a7854a97272acc7394b8f9a9e35625c5cd4f1aad2e265598e74970f16745174adf851a2b7a5c1caf509de13ec27545ad8822106427544cd8b5a133429d44e395ea13ac5a384e2807300e416747d58e2e1f5232cc1470cb12b7e33b867d0f1a2b7a062c03901892dfe2048b7d829a18ea08fc40d023e04c6204813108192de6577838f0f7d10066a78ab316620ef43698b51080123ee5a786df11f52dde50486b313e52dd657a88810ec12dce2868ad096e321ec24c829296df353c59886a7115e159a5b6c48b0ca12da635d83a496cb24cc57141a78082051c24481a696c7281c4ab89f296bb2b8c57740f781ee027c12e4b5b80ce)))) (q (q (ReplayFast.packedGroup 6 0x3c340208ebb1d223d245a18ae71a4e1254457849f0e8a172c35e85e30aa61afc5c98e8b1d3a1c843a5872314d226dc39884cb1eee29844748f211e5a3d0436c84f30a820efc1c2854b0c5a1b5c79e8f291e2a28cc5f486d31ca63954510886d10c61f542d9814d12be04c4479840889973c347488e8b1d3a1d2c53489b70e421c8c5fe88ff15c23c5462a8a3309e22fa45f28a210da5078e2508ae683931fa460441bd87c60f1462440939c563684689894105922e3c6af8d6d15d22bb430588c315362e2c6b48b4b1b5a2c7c49e86eb0dea2c7437f8c8b000e2b0475d8e9110f63d240e48e3f0c2e30d47258ca10e0618545738d27182622bc35585cb1646365c5c48da90e1a0e9471981bd1aee24fc2f185530d7e2e4c7458e9d0e421d2c53485cd03c62fa4519864510f62bb40e487e51582185c3b08007186a2b9c59f8e3f037a2ccc0fd81f9047e026c35b8b4315de182c020850d12ae132c4fd848b01a2194405e8093133a00043cd82590f6a014c07784d08c8b29cc7bb8547187e2fd2268c7690ac5078e6af8ae90da610047298e5510da218c4df41bd9c5636846af8ae90c16230c54d8b8b1ad221ec61a8c130d562b0430b8ca10c2a344c6458d2715ce22bc2e58d971b520e94719894105921bac5c78d6d0dea2c7437f8b4b1b5a2c7c49e8e4b0e062c8c5c4870d0fca026c6298a6f15de010475d8e910c1a1af42f185530d7e2e4c7458e9d0e421d2c53485cd03c62ba443d8c3515ce2d0c3f28a6f1582255c46f89fb0df61c0430c848b0c361d5417788d30c4e16cc3ca825f12be02f436881bd0cda04642ad41e39eee1d14469862716621b4c5f48a3314e62f820e4c4a115cd001e5768ac11d76344c4a082c90dd62e3c6af8d6d0dea2ba4748887b1e922bac6ba860d1b06366437e860b1916230c54d8b8b1ad2278c6d78b1f07ee001c6d08da9074a29540e48c250c2e3c3465085470c2a17dc35786bd0bc638d40e88e4d17121c0c38681e309422b9a0f1ce3f0be6391c72e8b931d163a745738d270e421d2c457872314d21b244db86d303c50726689894105922e3c6af8d6d1aea360c5748aeb0c1a3664576860b11862a6c5c58d6913c636bc58f8da11b520e9452a80070dd61bd437e83f719162b0475d8e911e9238ac71981d11c9a2e24381870d03923c342a38617194218542fb86af0d7a178c2a98b931d163a745738d270e421d2c457872314d210044db81e397d21cc45198f150ffa3cbc4608f770db223a42798f210a8222820e4cae90c162bbc0208e2b1b42230c645860d15823aec6af8d1310f629bc5738d27182622bc35786bd0c2e1f946298c350bc632845a185530c2a10045c98be91d0e3a2c5198e991d3a3ad43908a690b9a29cc5f08f7712ae237c4fd87c11506122c5028619103e1dc43aa867d12be02f40de81e303761914063413b822e31a2003cd1312820b243758b8f1abe35b437a8d751b062ba4575860d1b321bf4576860b11862a6c5c58d6913c636bc58f83f719162b0475d8e9110f63d246d08da9074a295400389070fb6309430b861b0c3a16147868ca10c2a17dc35786bd0bc638d40e88e4d17121c0c386813b09422b9a09dce3f18a617cc4988e4718962e4c7458e9d15ce349c390874b115e1c8c53486c9136e1b4c5f48a331e2a23fc7bb8f7514c2134425f82970c5e30340e4874518d9001e689894105922e3c6af8d6d1aea360c5748aeb0c1a3664576860b11862a6c5c58d6913c636bc58f8da11b520e9452a86eb0dea1bf41fb8c8b15823aec7488f491c5638cc0e88e4d17121c0c3868c051a26250416486eb171e357c6b686f51aea360c5748aeb0c1a366437e8aed0c16230c54d8b8b1ad2278c6d78b1f07ee36846d483a514aa38ac7198e4d0e0607445c4870d15de010409f8c8b15823aec748887b14de2dd42838ae71a4e304c24a84a1167e22bc3578e3f0d7a185c3f28c53186a391c2f18ca11686254430a8b9308023a2c5f48e9d14661c843a58a690b9a29cc5f08f7712ae237c26a897f0e161f0454180a5164e122c5028619103e02f432880070eaa0a342d98691095e257c588813b03b60d44017497f986a1ae435b8b430fca2ba45738ac116ea29bc4c5895711be134426a870b0f822a0c2458a050c32207c3aa828d0b6616f40a6897f12be26743b189d103b60a1447b842a980b3c342a38617194218542fb86af0d7a178c2a98b931d163a74390874b0e4629a44db873115ce349c457840117d228cc78a8f2f11fe23047bb86d911d213cc79085411e520efc79e8c05070931b60a685b297c32b047a4854717c22fd63988f2117e931ae30d8a8c98d30f1450b851698cf31146ca4c65871e0b620fec1fd1165318e5738d27115e10024f2c9e5068527065348a330b9a214a334c9c10cd131865ad8c5d08b9317e1be825c98bb09ec33f4ba785062e9a604ca1718a91b964ab86e4914330244504c5b89e61b5c2a0862d077e152c1c24c59875e305262bcf0d0a8e2ff25b3c1a912be2d9a62ac4111672102a629c901124a23f22a1c09b17aa016c2a14c518b8623843124c4f8f1a164a2a1c33912a60a1413884b110990e4624384f1072208d42a1476d82fa1db2617c115022e30bc22e4c4d8226077c0384c4b8be6397243ec6b705de1f7c43e4c4995ea2af45dd4aa395462ba2623caf5062a) (q (ReplayFast.packedGroup 6 0x272212acd1312820b243758b8f1abe35b437a83ed194203cc54d8b8b1ad22d2c37e8007074e02ec0f18f0d15da04c418a83c50a0e2ba47488f491eee2b9c24a84a1093e38fc2f98329093e12541d380bb062a0f14283852704aa2ae404d841b098e292a12ac527093e2cfc24a83a701760c541e2850709962bac29389f909421f4c24f8495074e02ec18a83c50a0e2ba443d841f08462f6c62a833909de02744a182550c5e26944d189a10cf217bc2df82471631132e22b841b0502315427784bd1286292c04b83810f2209640be868286530e445c189431cf6292c04d8aeb1aea278c3068daf163e0fdc384855518261abc35d83a514aa392c7308b891d123a743908329062a141c57480bb074e0e4424a849f078a2e0c4a18a4b01362bac04e84eb0fa621ec2118bdb04aa132c1238777018e016c56084a10fa621ec31784a3134a268c4d08a0b156e213426686788997132c56089f08653115c1948ea51d660fa45ca89b7082a3abc74c8e85172639747238e350bc6368435e44cb934a26842f744c798aa13bc4a144578afe127c59f8495074e02ec33f84ff0856309c4a18c1f0076013403880c701fe08f4478425589de250c18a878d0cfe2ba417785bd0c4a1d141a7834b0cee309c50b871d046608f412a43ed95da185a0e5c7f9039506b61f683f1035706b458981aa85c30b845c5442195362e2a1cec80f17190dd65ed89670c250b6e72f8b9283c72bb40988ae910f629bc3ed87490b7a05045608bc08283281c35b86b90fbe308a098caed15822bbc0038aed15d221ec0988aef000e2bb4574887b0a0e0c540f181bd0912160c1c78041183a19443f8812102822bbc0f18489000e30745748aed037a160c18a850716862b9c2638aed0c2d05064f8853315d60504574853315d62bbc2448c1d0fe20e3c02082db0b060c4c283887b08422b9c59f8589017e244c26581fb0a96115a0a0c09b01760e9c55c89530d02106c0a0823b01fe3022098caf51892298444d896d12c60f8c4ab84890b06154c1c78041183a19443f881210bd601042448b4305de2b9c132849f0afe244c0d38147046608d4206813103562bfc20d81bb0ed2309c1ce83750c1e25222f5c69501760e9c2f5809b0c5a19142fd45eb81762bbc1c78ae915d617ac1bb8c608bd7167c06e85fb122a17aa322c247123118b60888b5b0b562ca22fdc59f0c7d154e57a8ae91892181a2a5c2470c7d14ce5778489183a1fc41c780410ca20b6c2c183150a0e21ec05e853318c22b9c26381c7038a031a299c5070eea17fc573863f09972bbc2448651046e167c24882cd005a2d3c12e89a30afd131e020848901760e9c26381bb0356051c48989f7012e09ec24344c7874e02ec24489531292025c48981470ec6317a243c45d14951086574875b0b8a122418a850716fa106c55c41e395da001c5778041071e0c54283887b0fca30d435c8ae7092a2cfc24f83a7090e08cc11a81e312b21e6c51783d113f61ed4142848b183a194415480ff08422bfc09a842a890f0e9c35c8b43062a141c30d82ef0b4228bc4fd8285091619444a28c1b0351078e35b899c8237141c18a8ab905020e9c04d8b3303f207ec31a8533125d024e35c8b8705dd001e5768ae90c36187417d8ae915da024c30b887b184a06f43ed89070b0a0ecc05e80070236078c57342fb95ea0a5c62441e38136125424f85890a6611345f3411b8c2e026c05e850d158221ec08d848713da27fc573849f0afe292c22e8943044a05ea068c9b71729024e6d08d1312820b245c78d5f1ada2ba4576860b11862a6c5c58d69169636b458f8c8b0dd61bd458e8ac11d763d245778e2b0dfe24f40498489037a160c0f18d770c2e328430a85f70d5e2b946d483a51c6607447268b890e061c342a58d1312820b243758b8f1abe35b437a8da1163a38ac37f8ae915da182c4618a9b171635a45a58dad163e24f40f18d7719162bbc04984890c2e328430a85f715ca36a41d28e331c9a1c0c0e88b890e1a1abc0de85830a8e3c345608ebb10f63d243f282e71c7e391c17d8ae915da182c577809309123d246af8ebb1582001c64581bd03c6010430b8ca11b4235dc4618a9b1716344c30a85f715ca36a41d28e2b12820b245c78d6d1ad22d2c6d68b1f127a38cc0e88b890dd61bd458e86ff1c9a1c0c38682e71c7e1f942c1854716862b9c6938495167e22bc24f8745166624fc2f185530d7e2e4c2658f7714c203442638c55081210e40a6845d0c7602f426842fb93e20bec79089fe85f70bec5c98bfd1eee25bc4b6899c8a972bd47ba8c4912c63c8462b8b9305f60b9c2fd42fb9cba0bec48b85e3108a1af2268c91501b9078e5768ac115d2152c5748aed0c1a024c2a38e2b1b42344c4a082c9171e357c6b6860b11862a6c5c58d69169636b458f893d0dd61bd458e86ff19162b0443d81e31c7e185c3f28e4b19421c0c30a85f70d562c8c6ca8b891b521c341d28e3309a227c45738d27115e172c35e85e30aa62e4c3168f7712de25b44ce462d9e1a2b0475d8f4917fa3c844ff454b95ea3124282896d133913467158da115d218346af8aed0c16230c54d8b8b1ad2322c6898ac1012606f40f18617194218542fb86ab1b2a36a41d28e3312820b243758b8f1ada1bd458e86ff169636b458f893d1c7e392c3818b2317121c3457784890a8e) (ReplayFast.packedGroup 6 0x36543f98bf9127a38cc0e88e470e1a0ccc450871115ce22bc69385cb16761afc3698e871d3e3acc1f4872d0db60efc1c286dd0db23d0479689b7082a3abc1b8873b1496082c6ba451b8b8209d2254c5bf0a76299c53e8666894f2bb4305437f89422b9a004ca9100110dd62f385f306650b6607c8aed000e241c5e942a981f22bb443d82a90282186a154c87b140e146a093c0f915da001c43d813f05522d840938aed01f221ec16c81410c350b66503851a824f0dd435b8b4315ce128424a812715ce128459f8ae909120f145b0887b0eb6171416c8ae90b8a1d6c48d87d30c060bbc56f8b7d0f621e5c2df87190e2e10f443e8815139e15e216ccaeb07aa2df420d85b90b21049e253838f00821f4c1e284890b062ba429384a90c261ec43cb8b4f10ba1fec2df82d906fe14d45748915095e2e0406e8237046616cc09386648a6b313c56f8c55046e10e424888aa89532ba41c78041078a12242c180bb0276036c06f859f0466245456f8b7d0fd21c6438b8439087a0e7c40a8a4b0006011c12e44a795d60f541c78041092a2cfc5748489078a02ec09d859101be167c1518661122a1d3a1bacae909120f141548b610a4e21ec09f89f90c5e182c020838f0fb627d44058807141628043ff84a710e2016c1ba87ff094e21c402d880b15d212a430789370eea17745a7858d073a163c3d687550c7a08043ea8713152229f445b88a8895327e457480bd071e010424483c50a4e04fc57384950276036c06f859f0bf608cc48a824716fa12a4083437595d6142429a8b4f06ea2b9c14283d50b7215dc05f839d046e167c2578491024e313c09585168a6b201c405838f00821224293813f017614d4627891501ba2b9c24a813a8a6b02ec1e28a6318aa04ec21b80db0aae08cc29a474f88362df2332c14d080d164657580c504b214de0fd88f28a6b0e7c57f44a9873e1fa2253c4a115cd0c1e54887ae8553241c5e9413b82220454089813a8243241c59581019702199207cc92f15de04fc003887b15da03e435b8ae709421254090838f0a4e2ba402080bb0202001c57680f90d6e24740b3899c82030f142448b55183a1f94080836901b6037c2cf8233122a2df43f48309060e21c41f380471496183c2c78b4e82432bbc020899d17a624ac3f287b1017a1d343a7885105520f145aa8233046a0c240e440f995da24bc57480f915de0e3c2938041027e27e40908aed10f630d2090c3c509122d5460e812106d204041c780410176037c48a80db0466167c24485fb0b222df412389190fd2011c18383e681f32ba4689892f19160ee43548aef008238ac57680070c1221ec7a4813f13f22504164800b1d7603e46bb84a709422b9a253ce3f186a185c5e985430c3602f430e8ca107ba1d3414b85690912357c30a85f70ff22d547908d6d1ad22b9449381210dea35fc40086ff020224f406d8e4b046a1c0c6d0853517f22c8c29b8e330e1a12a472384a7115e349c2ec86bf05b6231207ccae915de24bc0208aed10f6001c09f89f901f2128457340f9986a185c5e9892b0fca02f4484874d12020f2c2448b55024204042fd80db01be167c12387710eee08cc11a891516fa2a8c3f4886b01f2212c02d8106820304440168101022a31a2497caed0c15247635b8bad05dd23ce575823f08d5102625f8aad081123162a38f0d114223143888ba091e32a2446f48c58a8e3ddc36d83bf070a1b7436c8f411e5a26dc5348eb31d3e39ec74246fd94e63cb42a38f410e722fca008c011001e26120b4c15102d229921fbc6fd07ed230e58e83f68dff1bf437f4541963a1bfa1dfc541077d0ede2a083b68e1b2e2438648a197123a2a422cb891d110dbe1b78b8e85930b245c748019b5e2c7a3fccd451715146657486550a32231457841c383862baa08dc11b15d51fde3098aec89b313645eb47df852a2dea3e2c61715d91ede51589768ec321dc5d2474996662baa375c151145d187e305861e8daf059c3e240b5803a02d2368c3c3030211e446a45898bfe2bb21eac3d50b110e4629383908d9325545ef4031817200c235ec91d15cd1aee44387f68d2b255435085608d232fa457840f780d203da322c03b0bc7044c0ef804d00e1103620685e2898f2b043ed89ff0c3a186c4b384c6889f250c5ec8afe860b045408b8943185e285c2278c54859b117408342a996aa2bbc182848909220b343b4814b0349031615480c48c5b07e40fd89128bd705fc0be82588bb324fc2f145538f6e0bba062c17f0189150e56087e513e114ce6d08bf886470c8c29942198422013c10c453386420f4c2c444ff9b2a2da2266cc6715c9104e5398412874b17641d244cb925620021b2c38306c9131e3ef8bcb04b5115e2b386aa881b357c49f43ed95760ca648387db11f909564db8f151e5a3ca47a08f3d0db2316a003cae915da001c57a8c4912da25bc4ce41e39292254c063825d012e01260248258826305045e040078262001c18a850715d221ec1f680bb074e09545308ae709421f4c0f1809b047e1a04628854283c7001c0f18ae915da04c418a83c507da095455e8ae706522cfc18a85070a4e135c25f862918aa23a420d845686530e443e9849f092a0e9c05d850710f62bac4748457050a106c14087f718aa13bc4a18a4b012e0ca430d82ee865318bc251896f091610340a3825904c6))) (q (q (ReplayFast.packedGroup 6 0x220c43f82ef0c5e3ddc30a8ae715d23c3425085471c7e17cc30b89ff15d618346ba8d1312820b246af8d6d1b06366400586f715ce22bc5768bef158200e430086a9183235a44f1880107ee1c2475d88751d223d247908941059235b46c18d99100232843058c8b1a4e0e942ef8a5500910746444888705de22a20e5c889110e0bbc435403997de001c576892b15821f940e58aef00820b3c43d8aeb15ce2bb445b8bef000e0b642508495093e072c01c8ac115d22984585896d12de267201ccf7715d218346ba8d1312820b246af8d6d1b063664457860b19160ee43548c191ad2278c4008e2b127a002c37b83f71c7e392c3818aef00821f941e28f490c2e0f7409d85670d5e2da471981d10e1a107c01c838f06ca0db4328859f01ba292c4098915008e081457b8b7c883f182c02087e5158224ac3048ebb11fa1d3405e859f01ba036c48a8233046a2df46d087e9083e288439242cf983a0b3c182c74d11f9072e5758bef116e0b64574860d1aea344c4a082c91abe35b46c18d9900161bdc57388af10f62bb400384a10c16322c1dc86a9183235a44f1880107ee2b0471f8f0d0c123d242f9813f0c2e186c3848ca1098e187430a85f714ae1abc7bb8b691cf629542aa8e4b1cc22114388891b094204fc56087e50c362ba4575892b0c3a295c1e2849f0c1612541c88305017a241c43d837706c219942d680dd122a313c32f879705de27d40e588249237246c69385de923717cc71f8e351c8e0ccc7428e9f1d660fa45ca89b7082a3abc37187830f3a38a247ac7d315dd22de5758ae9116e126457348f395ea2afc5a948c599160f7245bcaf5107a220400348a9948e29144f8486b948e291431748618032005c00d88aa90bf3984386482591722142372c7d30dc9205659d860d15d1012671a81d11c8e1c3440a8048903b2bd41e2850709c91ffe57486b50ffd2056199894d05b5104e2e68412901717cc715460181e60ee465086011915201e2308009107a001a3ffc60d16751fee60982148feb06bc4af8ad48f5f29c432447ad8f4a20723c2caef0fa2209432e47839c7e17cc5e641c9839208cc06d476190be21823a7c2a70f390d766b489e280730f145778ae9091223d4332814706ee0d7401c83208e4b3c347198e47066622843888723172a26dc5348eb31d3e3a1c36986bf042b35d410a8aea8e2f025c34047138d2228ca1dfcaa90eba18fa1c2c3bf07091aae3ed8ac113e9042e048810a8d33142c22684ec8d0f12cc569468595d21c5c342867482c307e40b044e38f1a298427146658f1a29842d6407f83f6245403f4579862a15e231ecb69188a0e92311c04118c9181e14287bb157115e61d38578845f07dc11785648c073abc20a45f58176293a2eeca551c9517160fd807e8b832e142a745b98c3a163e30d85a08af3142c4c842d997de0b6229acaeb0a1607e434c451b8faa19f2254c6ab0999129e4698785046e245406b446b83f2124a21bc1fb092503e605b80f8883b187430d899d0f061e6c4bc441b95de0a9c5bc43fb8faa1b9a1dbc3b707f51066725870315de155431187f50e4a2da2204cabf14ba2c2a1cec9e317f10e2e4ac876086ff04642cf436981e61a921afce6110890b6616c8ac115d90b66576887b000e186c16c435988fe159216cc91d186d0aa64ad86870d3a192a11dc33305b621b435f89bf167508565748d5f0c1a26e2004c461001104fe4958ae281f3025c085404991422fda004c13f13f2001c43d8aed01f20aa41e282d915d21f4c00484a9097e298426b8c550836107402489f9081227b430340498092183c20c84a705dd01261e28c5508762bac2848b610a4e02ec4e3804916860584573823f11e6049c1088369011e0e72024c3c518aa10ec29389c701762bac2848215086e298c5b089f913ea25d4245814d028e0dfc1af8359071619842ab8aff0476088423580490a2d0dfe06e891500c20dfc31d44a985b20aa40048aeb15ce12a425e87c689530f542848b61078a3154272841b03f60e0409344a78f621aea20cc87b0c5e25b44b78612873b08042ab437f8ebe145a105ce9f1d65080602683e6824f1e4453b400995d22bb400389f9001229844cb896d12de2672004cae90c1a03e41bf85f31c7e0b646d0852705523c340938e2915da001c3048f49027e27e46898f77094e322c1dc86a9001213bc6af8e7b15ce349c60988af092a30646b486ab1b2a2fe47198e4706663a1430b89410592002c6b686f50a821c242aa83b90d5230646b48d850bea1fcc49e8e4b1cc221143888e9f1d660fa465080bb0c2a250c2e58b3b0d7e1b4c3718eaf082a26dc47f8f150d4617941b88d7501ab026c5254009894e03e41bf87d305b20aa4576800710f604fc00486b716862b9c30b83c518aa10ec29389c7017610ec21c837106c624ac4ce8a4b01ba1ec402388510a5e22ac3b483e710ba016c06a807080130aa41e282d916c2315420c84e5087a129c7bb8aed15d203e41bf87d31e1a049c71480070c1221ec4fc862f13ea282c500820b0c1e1dd42ee8009073a24dc3aa848f095221c45a7863d0b1a163c3d682010faa1c4c53e851b1601082e2f98e3f1b42344c4a082c9001627e46af8d6d0dea150438480bd087610e40948ae119160ee4354860d0a4e151c7a4813f19420f744e385f70ff235ac3558d850bea) (ReplayFast.packedGroup 6 0xbcc17a82f90a56149425d863f0c162b5c208824708ba097451b80a10fd101ee4838059093a0cc417882f30b5a1e5c4ce88dd04da113203ac06b03160624226406b817a02e457780cd08ee01b417c82f3093a0f34359847315d21d6430b80590ac22b040c0846f0a56149431f860b048e01d403d806b08ba198416f856c80eb0bd402c84ef142e1aac4a180a10896021c0f28075080d028602380a106e501ae3ab8059093a01ec14c827700d6096213bc45d04ba022451b40b9817a2ba43ac80b90c2e01642b08ac1019a12741d781810d6612542b68475022a045c0738471059a09dc17880ef05fa0d0c2818a1688eb01641e6849d092a15b408a811701ce01ec22e83ad04ee0bc407780f50686104427d850311910b3602c849d059911c643a813e80f7021c205807b00eb01d40ec43ad90ea04fa043c08700f20762067c4b3159102e630b805915821acc1d480bb15d21d642b68181092a039c18a83cd0a621274237847715de11d4238811501760ea402c80cd0bea033c05c83ad070e17243db8b8287f71a3c1fd456d80b2152c08345618d662b04066849d15d21d64392880f034201640c086530ada12745608ae90eb21c9402c880f0302194c298861b133216842b0456d95de11dc0368b0505e62674000886e8ac3186c2b080e30ada2672392c3cd0f9115b6483856d0f0220e447e4653848e1c9205cc0b90ca5172602c849d075e0b5c32f80110b92271c07c447388e60bdc0364929871e0c842fa491b848a111247ac27905e60bc22d6c059075e16b245fc181116f1da40ec45d18b7a1742454c771091d18ce11f86328f0b1fc414f89d50b0915662ac8aee81d71a3c28d40cd926a03ac57a80cd0fe20acc14f8aef1102241c2c2882b0cb5033607580cd07c62ba4394caf5157e13da066c0eb15ea22a4066863711022ba431ccaf514c20852066c0eb15ea2bac4548617019a258c31c40cd893a0ebc02c80cd126a0a0c45d845d0e521e1404880bd143122a60758abd15e915be544856f047e2baa444c163135d079e0f3825c90d72a2c57a4825848e2b2a29dc15908b912562a5810281d71acc574875901d60f7456081a081d72b045748495053e2bbc24e87f10c2e01640c083cd126a241c32d828b075e2bac3ac863f017a091c3b88777059a041417680eb013a059416b8ab70a751256359849d104a01641d7886b019a1254574886f875e01644fc8759093a18fc05e8247020a025c1e582cc90d724d405482670e512096359849513f22ba43ac81a08ff7280c4fe478584ba112c02882f0892b0f345748617075e12540c08935093a11bc2458b4d15de241c3c283dd15d613d43fd472995de241c394449580b2127416b88bb0a0e0fbc54f846f037e02f424a4515847e1452409c8fb0bd2120e7908547117d0406241847f0201201e437881e8ff727fc31743cb83160f2a394caef05e21f4442e865b8cb62bba392c16505d91c163ac880e8d57250c57f823d146d19ae575823f042119964578c188cbf141c587462f8c3a186c4ce80e3151a19aa1eec059047e0f722d6c5ad15dd18063b8863e8783045c1e045f782b226ba2d6c2f10fa2217432e4589825a01c21d6c50307590846575850902c608422c1c5091611159e57585091251131e6b489d917f10c0e23d83028953142c58642cd839a0b3224ac0cd059900462838010819b02bc06682f088c30444566441f82b210ec45344198ea210221eec3af17a9095674886910e9628cc20a82548797062412c42a18eb2068210dcd5f1ad212a457442158a922f1429e41d182222a3a0e5c0bb047e026c1d3895283432e3431f41299c7e1c243828e531caa21b47258863127a1ca4024cd951001001e3f28006807305ec12e400795ce128401c800710f62bb4230836504362bbc244800700920e0460e4049843638ac6ba8d1312820b240058aeb15ce0684577848915d2183437b8d5f1ada360c6cc86ff10f62bb47868039000e11840e88f771e9238fc4fc88af1d7621d40e58e910c021aa460c8d6913c6200449e8e4b0e06141c2c18547009221ec576800708c200e41e589fe80933c842bf81290c16322c6d087c517f2328402485f70429087e07983b919421624645421b807223bc71f85f315d62ba43068d751a2625041648d5f1ada360c6cc800b0dee2b9c4578007034227e401c86010d5230646b489e310020fdc384887b15da3aec23083651e1a21d474883cb03a23ddc7a48da117f229542a389ff1e421fec02441a18072220457a4039800e2bac4038ae8800f00e4003848911e9001e57384a110f62bb45f780390916001c2448aef0e16182c4958617120e1aac30d86b905de1ec410d82a10a5e06845cf83370abe0d5a003c7e50072001c5778488800f00e443d8aed17de001c245870b043e220c17786aa879721fc4418ac111f10e9650387d30e15072e43f888305de0f2a01cc87b15da2fbc01c81cb06cb21fc44182e785de30d20e5c1cb05ce22dc1e2887b15da2fbc01c81cb0fca074473d8ae70b06151c7bb8e3f1abe2ba47868f4906ca00e43f2887b15da2fbc43f8ac112ce26721b2cf2111de38ac6ba8d1312820b240058aeb0c1a1bdc6b68d831b321bfc4578ebb10ea18043548c191ad2278c400893d0832304c35742cf80820e3c06d41cb807223bc45b803910f62bb45f781cb1582)) (q (ReplayFast.packedGroup 6 0xcf2143c11707420422050c45d138e028205cc0b904b9095612e82690a2d08a6748874b14d23c8478689b71e5a1ce42a38254844313345fc410b8eb2042a10bc267053104fe48a863a827709741f385f682472bac04d82168217260c574402f9376096402980c6802b2ba423c813b005e13542648ae70302126400a811302220834069813e802b135c57685310c2e2b9c05e801509aa2dac085859d15e20ecc05e8089030222045718aef0eae09643c1410b95da14c430b8ae709ae1f1c0c0861b017a18740178935002a135425f8b6b1296042c57384690f21042e0858259149626f415683b315e224545308ae30b262bbc3a680410b3e1464110858103b6048a110ca6115da11a414b862b14822d9c3768528841b2b9c3b4825d02b21f5a0e6c163047e08720e4c05b108d066e30e861b02ef12cc12d851f0d2d04fe057867e827700bc298888d15da27e45b584d7099212fc26a80150c3a02f430d813b15de04fc578413b95ce0604576847b00821d5c09d888d12c22984578413b89322bc40bb8ae709320604446813b0ea210242b78aeb1636058c108808f0c4905de2c082690f060964044825d0ed2173c026895d048e15bc31f89e914810226044881a8277297c3a88a528217025c11040fb8222042a076c0970ca900be00a84d50992135c576853116d62b9c0c08af1110229840178adb0c3a02f430b861b0f2203b42988aed15e222040178ae715b6185c3c8861b017a18745308181002a135425f84c909ae2dac23d8041158a03ec34387e5182216744a581c304b208a44de40fb8a622bb45738af1110200bc56d8ac50c2e02f426a84c909ae20ac3f28c1081db2bbc3e8813f182220ac2ce86871296070c12c8499012e1f5c52580b30a7500be05e8ae709ae1f1c578888115da29840178ad312d625a44ce402f81f614c4578888115da117c22a860b15ce060426a84bf0992135c292852b16d607241d983a115c6186c30e8aef00820b5409d8419005e03c407681cd18c100be3a8804114c222040c080db01ba167c48a812302ee076c0cd825b0cc61e6c23e87b5011a00ba0e4c0fb13f22bc44408aed0c2e117c22a8a6115ce060400a84d5097e13245b5859d1296072430e89970c361d4428b81df050d07265738aed03861f5c0ac820d050d04ee531813b03910a1e01d861f0453245411441c383b6077c2e9876881f727e42988af111022bb43f8861718a6117c5308ae70302005426a84bf0992135c2928b6b0e9a02f405285231056167430e861b129603ec0ed81df0ed21a1c2e940fb95ce16743eb85210fae05943f888810e9a16144988a6115ce000c00d81130076173c02680710aae292c12382dd057e03ec0e1809d0a9e0dec57783990b36168c1cd8311061e0a1c1a58a628a430564106c7d702ca2b9c12e80b3013a025c10682590046133c12385210ba709ec347434b9426207a114c95d02462dfa110c94b04b1005600a8af08247257431d85d312bd01e605a822104522bfa00ac079002a099a03cc4d5002a02a403c84c915da2dac295852500022bbc48388810c2e19fc49a8ae902420d2c530899d017a1f44608833901362bac573812310621aaa091c96b15a501e65768531075a2bba00ac5311102000426a84c909ae2bb4292852b16d62ba45308015120e0eb45b287d1133a304405e886f00f22714140803b0226117c218867f026a2b9c0ef804d00e203fc091844e802b135400a801316d62bbc23e877890df25ac5698ae710572bac04d823f035e254a03cc4d509922dac4e2828108be109c218807911ed204e5748a6f15ba1d42043c08715e91f865e189f28f7b2bbc3e88af280c7018c023833e8097019c025833e8f6f1b845738d271a5e19923d0cd69124e361444c478992561f943dd88468f0b14341a2478382be1962392c3a305062c1a37ecaef008212443d046ab8b3a0472347c8f70aed13361dc86e11a5e30646b58597099a2ba21ecc28107b22dca330c281128d195e7a086438db211c231ecaf5157e220429e462595ce07544e587688beb28244f945c9922a18922d6c68d0f7916962e5863c8b3b04445ee456d9aee17622b0c095188113ee1f183cd0c8512761d5839f154911d665086150d4d11ce714878288e31b7c47d86dd13f20eda20fcaf111061e220f5c3d71361079e69c8d3b15ce07ac0f34411813a195c081409f813e01e410941af95d6055c314402b835e2514015433195ea2aec44685a4864f0cfc17ec3b3108d0bce1e48576823b0f9c3f4804d047a047408342df91fa0b363f0899c85633c8478b8f291e86204a13bcf210df907964848a30819b3c8478b8f291e861b7c1db86dd0bd2120a035c06b053e2ba41598aef15821fc448381e50eb21e1406687971056196a0f2c06b10fe2b045748759019b0ebc30b80590c3602f4358899d092a09b406641898a0e0a0c62c82b0819b025c15840878a121392035c06b15d2021c1f18728810f01ac57a8ae91582021c440863881730f9c050c2790861021e05e806b15d21d645608b530c2e143c20f857f075e1174359856c80af0e8c0288057065a23da03dc8110b3a28ac4fe407595d6058c193406b817a1acc03a806b15d21d6430b80590ac20f3456080cd093a021c03a806b15d21d6430b80591582283c1d784950ada039c03d82cc810f2bbc23b806d08de) (ReplayFast.packedGroup 6 0x1084609821a8d97149c2968afe8d930a94155835c8d5701641d481048d370c5455c468f88ba110413d8576821f2b9c2b181c302220244087453395ce058c4b842d981c60b62263cd771abe3684263435d86ba14ca1a1c0af01a60d0a1aec76f06b91a1e0718ae28cb736843f9421b843636845fc42e59eee13747ba41d58eee207a013c02710d20752168c2e505a119662208a4a8057036c248802a827f1d7c09f80dc8caf2bc443a856480231284008423b8bce08ea32acd831b31105e71f85f3185108ee20b823a8ba71b3c2e94567940e2ee2118c23115e9077e18a831915e22bd455e872a835305343b541778c3605da042c05103be0762027caeb02c6009c2b38211009e021201fc03f03be06a2329c19d10a1190634986ca8c73357c26646338d6e1b22099c13315e918c6515854282a31f940a84399941e0e62315c47711a917061eb85c08b6f2ba43ac82dc8aa329a451985238b9a09da220c9c70882111c4a144c18fb62d8a256caeb02ba1d2206cc2370082036220bcb5106650e4e72383330a4639521b1c21f18250a2e5a4862a84fb3cb4398865684af0d8c3a682de83172b9c0c580530821094e576861684a309742bf424f87a60964226826704f9092628384ac84832b9c140833e8463141c2a84207878a1fa420741fd95de1f6c577890714be220457780bd04ae1e943498957131e1f2c3d7865b04620904103825f0b8607f2120c7a514be1a4c4ab898f1102094448a824f04a60904124839307d9094e2db8416849f297c12987a50d26255c4c78231110209442e1825f1386093c5808a5f12ae1a4c3d2898f04621d9412f425792ae2ac452982570efa2bb2129c28b04a61a2a128c24f11661b9c12882490981089e113867c8c5718344df8aeb00062cdc12e434592ca0d121ccc7db073118462ea88cf118d0e663598ac1073118164b287ed13f517de5768bd10341174e36688cd03cd0d765748d5f06b90ade12d87b1166904f62d0877c8267255c15b40a3814604cc09e8afe810b02140ac825c8ba324ac2e7c8750651172608389491359170623d829f11d915c62b880c6856f297c15b45a58b4224e22b7c2bb057215bc3a9459b8786126445d857f027611742c9c04d018d15be0af83ce8ad70aec3c845618f1a28f4275407195d2297c34680710d35155e23d847d09f501c637985b28053077c0268113007600a403843cf84b20f3c32c454f805e096429e845c8a8b2bbc48387ae8a7b2b9c0bf823f00a618c229dc509078a27aa056c0ad122d05464b18a2b13e105260a8814912c628ac47c4523866608ec4318e528a4321ec423438b8fc60e2a28fc87912ae2fea28dc16502c617ba187cabd052e0c3a28bcae70932241228ac14b03b606aa289caf5123e2eea27dc18111a90dbe1b78d39059225046898b451a750cde2458a1e8087010c19b40738fba01ca266c5a515d112a614e89288203040457844a791b2129a20ec8750839053e2b584cc819f053c06742218ad6088224dc4a915e911ae28d8ae8886f223447844118a2a2b9a150c2a115d90f6e3198ae6877f182c5764303853e0c0a1c1c43715e90e062358af486a70efc576434590ee2f2a163c879179d0ade57a8641177a14f2044c0b701110ad657585c10cf50abe1238410855b0ad440b41a183422bb202ac2b700a902b6010801d03cd02ae020876a80e71ae417786b701c628a2012c50d0fe22b9c012807307060db45768377015602b41f183c515d21ca457840ad855a035411f809b0206016402d80ad1456181c42388ea815b019402c805b02c60f9c2bb842d050a21ec42388ea8157026c0e6407395da185a012cae706da0e0c0128bf115da185a012cae706da0ddc1c18073055e02ac056834500e60d4c039802515ce02ac056833f0002004c1b6837707061fc4149896f058e18421a2caf50a162bb41a2861681a33c340684345867e0ab406a809b047e2ae4081834500b6019c3c4883107cd0d4e57680010d6e2672163c2ad01aa026c163433f90f628ac2868512858f258c286878505e6019c1f3407387020ddc5748aed00e60cfc57681fb058e25b44b7899c867f096413681f9058e25b44ce42c795da1ca4578407380e62bd2012caed05760ae41c08377058e2b9c0b18024858f2bd41eb8772855b08fc1634025804a2ba43dc8ae706da0ddc1c18617013608fc5258af115ce060455f888106a621ac5dd863907c61264312806500962a241094099945624e202fc50d0afd0096573802507b61db2012cabf054e2bbc15d82b905662b9c1b6837707061fc43a982650132195430b8a4b0ac208fc02f805b004a0ab45788ae914c217241a9861d11d60cfc4b088b9117a126c5a984fb0a3d0cfe5968605067e0a1413888e10a2d147e1f382d28a2f12c442743538a1e142c5a9410b8d12042a090c35302422bc2040c11101020372163c09b058d02160ea80270109085610a8af4899324d42a244b3879a1f22034c061008e084a02ec06900ba084a22fc2b11e5a1cd222ac6e90b6510662ff8aec804f075401382ec844b11741128942881328ac4ff854287370f9c2bb43998fc227d21bdc653039f2d040e7434b940e010457742618502098219ec95716ed0c461f1896305a909e613c8ac2861f1acc44942dd8ba22ba216acad9084d0ac67908a731e5a0ac214cc2850f76))))) (q (q (q (ReplayFast.packedGroup 6 0xdbe1b78d6e80170dbc00542c9859235b2379c2c91add1b86164800a8d5f242c35746a9921635aa1dcc3b90d5118e61dc86e081e703cc354401380261bca064c0c915d5013e0278ae6829f053c31c456f830215ba183c30715e918ae1e1862a856f1c14576425793f2095a0c3c187056d093e14d824e899b053c26641cb92ca072a0bbc3b102ed1d4623c8a488e2f2ed438b45d58c162bb206cc75b01b10f3e53589b28133253c04c417d82fa0f3a13fc27f15d9169e2ea85a689cb2bd428581fb063a1392399c87915cd15b62728af4868b1f641a244fd82da1cca1b1c60b191612341b187590d660682246cda107721b8416487b709fa230c3f9848d0ad915ee2bd880d101204023a7cca10c2a165a262c5310e9d12366938ae7194218545b7421f9b42349c1b78aeb1aea123410f88c30f6e1312397c72f06c7349c1b782e109fa368446187f306c615b2397c72f15d91cd61d38c3c8e5f09fc693836f194203cc3db84fd0e5e349c1b78ca101e61edc6b78d5f0f411cbe1fb8da10fe502d602e80b48daf0df43b446998dea1a62363c7f311851a663af88c2898b13143f946838a0a25b44ce464f8c9e349c1b7464f8016357c6b686f51b4215022e5c0f30dc115b66b78d6b169514f655e89570bd9140e1eb84fa82a72bac6ba860d0ca9033e0a986ad0d12033a27ec00b1ade1bd2262cd6f1b062262256cca10c2a0e32246cd7515d6002c37b86f50c1a35846b641f3951a27f20f7c9811e1907b60f981ed03de3082239c237034111160d9842c879f057c341419b8b96066a1bdc47315dd0bae71f8e4709d9034678687110e46206406842cd847e1cd2135cf2f0e55072e3f18978835f2b9c123816506f5066e40a856c830b1214246858482ef0914281852d0889055e28a845c82471b8c54b40ed830a0f3a006caf112c600345208ae8813f0164175400d801a267407681cb02ee185c05e8123013e2bba091ca43178a055a04fcaf114862a1c5758123013e12b4573409f802a139c226809f15cd048e5438a850a1e20ac57340ed82ee00345218a3f07660e9c4ce82cd03360b7c052893501da131418e8af104d6241c577814708fa1efa076c3a7001a0ebc0cd8935147e290c16680a507660b7c4ce87b3039605dc5748a87147629fc53a850f017a03b454384ad15cd03b629e808901da2bc448a890715de11dc5738123035e13f457785ab0082194227ec851144e13f4242453d8c2e0e9c521800d133a00040bb8a8715d602f412c8ae7013e2bc227ec7550e5e19da0e5ca8715d605dc006861714862674000876f15ce02f45f883a7013e2bc20bbc00d150e2bac30b8a43147e2f1405e84fd03f207ec4ce861d0fda00043b78ae717e20f7411f802f07660e9c0528a2b022223f40bb87b30eca1b5c401885109162bbc29e8035039513f654387c715cd072e2d5865082af1f3c578410b862a072a04fcbf10eae219a006c88315e202f42878a87150a28fc52186170d6e09b45e2809f08f20f3400a8af1017a143c5438a850c2e09b4575809b178a00340fd831d01da1a6427e891509e2042c0ab818115cd055e573823f0e9220ac143816507621d44325409f95ce2bac515809f062a11345f8875710cd027e5758181047e11e404d87e513fa1e1c0ed8157013e14540a5864f0d8a1b1c1134787847e026c0e58953076602945718aef0eae010423e878691071adc204486787662d723c3caab04b11d46552814d0355042e0858ae88d83052c3b540ab846e053436080aa83ef2bc452e879b03ed1c5e4f384f68d7f2b3c573427f8d662af415041cf95ce12840b1827f047e01640e746bd95ce08fc433441b926a1e9420d465394e63c8479682b113f203322fcc63f172117be1c5899c8b6f194c42345a78b861c6446785f88a672bd414b875089db30ac199404b8122012c52544b595ce2a940c087d688ff16dc2d043db89ca00541eb84ec85b70ccc16d8b510d7d09fe5738059094214ca0dcc27f158500165768af103721fc415982a715de12c4449888d07b62bc40dc87f105660a9c57784b1110612d45d48005031e27341e343db90a20a143dd831713ee141c57a8abd0b4d001612f879f000a11fc46d8317074e1c5a0dcc7f105660a9c57784b1096a06e42c58a2b0f0d06e651587f105660a9c57784b1096a016c3a986bd048e2b9c24c826d112621443d989ab04b60f6c2f781b89127269c4d48850911b268c4cf88509107266c4c9885088df0a9c298846e90f30604010801d00321264106486f95da182a434caf50e522f14479486382b610ec215481b996e32d408c4817944628044fe47e192de25b44ce47c9874e04223d7c3a7017a1672399c1730e651e1675288d71d4d1e0e43d849917811de657a887910d51dce062825885db073c176476d84d2097213ec9b704f91d963f28b148487090c222475f8f421fca3a8cbbf15e9139e012879c89cb139c5b584e48e6b1aac0e48104840310e421d845d074e031c4a48200860f1dbc1c442b595d60ad43bb88a883ab207c0ea83068e573c342a388c10e8228e2383c3950bf51c0e1d9893302091bce24c8a81050210ca373c2ef0525032657382d3154e032402746cf876602944e980dc8d4b1c0c3838b511c9517fe6af87a084e709cc58b80d30cfd10861dc86a48437086c1dc8c8b01e6328457685fe8437) (q (ReplayFast.packedGroup 6 0xcea058cb5b01620cea033c08f0af2019c3e441a995d229bc1468295035219d20dacb5717d906ce52f81b3038222541778aec83670f3423c8b431576237c28781b3072a2bb20d9c2d915da02f43f286b30c2e2b1c578816902ae0a144d8857707f206ac0d981b5018d1c36573803b0036006400b88ab0ed606040c1848b0b691476244848b0a3a2bba376c88114a519e67528ea7115a03bc47088db1029089e1458b3c80fb01f4113466f9d0a11ba2b0c35f12061f3a291c6d31055138641280c689ab140427c8afe84fb1b8c0918eb5082a0fa413e44879d6a3abc35184150a4511be78681230dc628cc75a8f151871119e3d985b6872b003410a436f88f214521a5c549042a143c2cd42df94561e2216cc3c50afd09de13b827b145610e45af8577078909de577826901eb2bc41b28c350d6e1f942378467074a1c2c57886b701ea0f444ce40f59a4e1acc6898ac10c16322c18a861715ce22bc17088c5181e0dbc5a5861519423aec5af86b715e21ae416c834b0306122c5f18e2b15de193c2338e7b0fca3a44010801b1736007c1448f4904f603d43a68395072e029416f861b00e6368441c87f3044238fc3b28b2f1c6615541af8e470e1e3a741998eb31d0a29a474c85cd1d5e28cc13b8f7709aa136c48d83b50aed03d61a5848b0ca203d42bb83c488df1f94560846f15e230d435b83d1133911be283827b08de09ec2838af106ca2b9c3f28ac10042006c05288f70aee0f12237c46f0262186a237caef186a1ae43f2861b0b42010433f870b01de2db2236c9f7018a0f82233c95913390d0635b89f286770cec5af834088ab096c1778ac888a70e9c243444390361002113c43b044e1a4c207400f801e1dbc0a143db95da00321dec88511021382091c12315e10eee2508059075223d21bac66f035e19e2165cda10fe50aae23d846e854f3a443484289964a2872118c85f01c21c32092c5e706ea1f3c415410f86be1f3c070cb511c8d035e4138e54816f025402c845d016e156a03bc6e31d6a2a5c4e0403f817a2522013c027007e2bb2013caeb004e2bb201fc03f15d1011614286ea807f00fc3ac8044807f277415389df08d200fc4ed872900ca314c233850708a62b9c5128a2d08da2d6443d8041077e011411b875d0ed6053440f8675122a035c1cb80a512360e54144406591022844118404588d2276c153872908ce00fc283845313ba27844e68ae7144a28b4155863f017a1874022814d0cc61144226847d1102263404b86ed0a3101163b885b30e361ba4242864b0c8e038c2b982de807f009c6ba89dd054e0a7c30b8ca10b96276c4f089cd15ce349c69788030de628ac5128a2d1c7e3aec236846716b20a94155846910f636845748d5f0c1a1ca41df86c702a6141c1ae8c8b0cb61a942ee8615021e220443f887514222edc2b08f771d2201945158ae708da119c5ac82a508d221ec11b8759130e00fc020873300de2f8c4ae8557137600cc378804501c20e5c1ca83b108ba044413d807680cb18fc05e899d048e1dc4136859308fa00f4143857f067e344c02088af008a08343ff83b1010238d41758e7b072e0b2c15f8e470f6e15547158e5300ca191c2f840659d3a22bc3888eb314d217347908d1317c6110c39683bd07760192087c2a713ba276c15282ab13be28b45128ae715d228ac394850708da119c5ac887b18a6049411b87590eaa1d744c38a6d103e0104399814d00de257433a844d1376119425789cb121a02940da81b317a6043a092c9dd139a2ba409289db13be27741538a2d144a27845738ae918a618fc3b88247017a185c3948a2b0a0e119c43d8aa3122a22ec2bf859b08ba028a19fcae90d12115454a412592122962051c6cf0b3901963898652804f0a9415589db004e1dbc3948ae8804f28ac28689db15ce119c444887b0c2e11b40b187d7024a08fc01384690486026c19f81cd0c1601940308ae90e5202f42ce8373050e0cbc05183da8ef721ec573823f02c6013417645938226164a196c833105e197218ccaed065a2bc418a83190ef60c5457a8abd15e20c641f189630522143c4358ae88ef73124574432d862e057c439832d00b21dea1dcc3b90ff2349c21045898ed2162412e482b9cf62bc4790886484ab160412a42ed85da2b9a382cd5f0e0a2ba21bfcae90c4e0dfc2d3470596421c143068d771815206624487f4902b0a2c60041a9846e06a2406c9350ca12026574838b04b61a3433e40ab95d224541468af1015629bc33a41e783ce302a401c8af183120064578c0a869b285442443478ed231743b48347069a2a92335caeb0ede19aa3d1c507050631621accaf110ea1e8c1ac45d98de6249a121c3b10485104e71f800b0b9634bc60c86f30dea150438485550e1e35a46bf8b211c66322c30a85d9172e0c7c2f282eb1d0e1b8c34886a31d6a1054209442582be109460a82588ec31d843ea47e38f4a241c32e404595ce00f402280b300960832207c40f169a102a3eccd7f00910ca644083288de3011461d436395820d8a079c0f30ff2349c1b444198b9618e4650841919151a6637886988d8f1b8437986f502a61b1a09fc13f15d1153e2a78ae6871b172c1c647cf9cc621123dbce6311411c36731870c8da7398445043bd877a1b4a352ca550d491e1e52a8e4c8ecb24f4352475f9b2e2002382cd9717f1) (ReplayFast.packedGroup 6 0x186c05e891d060900ce6898ca1191618e42568803008a04fc3648e33060638fc723860d0de617fc32d87870eae0a946d088af0ede18546af855907261edc1b1876504622cec0208065179a3a1c74f872116063aec53485cd1aea11645608f211d2200cc15389e91466349c01e80270fca29bc560888118a60b044fe86b70e8a189c469825f0f2a267201eca7315663ddc22f403380b629bc02280bd006608dc31388d30bf21ccc12f82470ae100ce0c087570a0e01044c3894500de155c226803d00661bc444b8373072e0ec434742bf933211fa032ca6f1ca6019415f84a6860b01045f1850705b2055c0638247048a17e42fd870712ba0e5c3f4844485832b044eb80af0eaa1dc42fc413f8fca01045378ac103e2080c6ba813f10ea24ac30d838b17a606d462980bd02f226741738909041104fe0558f770c1a3aec7a48ac11a4e04fa104c68d144a075406cc8090cea245406c42038fca2b0402d8209040630f42898365178202940c686b70c3626743a284a70b421e545f541f18fca2b045bb8afd12b2267209fc363191618e465084ad10061bcc2ff865b0eca086c71987870462344c7488615115e357c2ef85e705b61edc74e8721160615441538da1080102ae3f28a6f158222044ab88df1506314c3e0808d140a02bc40f875502f216cc33b862711a616b43ca825e811b255c3f28ac113f627cc41d861b00e5019648b801d1ca62a7416085c30e3206a2022c0ab0b1a01145788065129e0f440f840658c660f444ce40458f8e023457780ab03220654217819d15e204fc2c5847b0a060f5c3f286570eae019428380270c3616840d7845104da057c12d804503d504fe09f83c4835f2b04629898d150602bc53c89fd00e60a1441b85770b0a19a4242413f811a2bbc055819503222b040c7833b008210bc0ce800315e229bc3f285070b160ef430d85a101060e2c3cd86eb050a20ec41b85770e1606bc28383bd18a624041c7831513ee09d43da834f027d06be05784e907e5020e2d087e51582016c177825b05ce2c143c1826d068220fc0b2857f112206bc4dd848b085a18fc11b876b010609743d78305092102be30c898c81572bc405583db01562bc405743db929e0f440f8c7490c9502be31983d1133902ae3e3808d15de01045608af100b61f940f8861b015621d41c5892b123a2f4c629899d017a1e0c3a6890912b6296c2b281af0f8227cc31f81d5091608dc25781a88157186c0468aef15e22b040f885070fca02ac3f28041158229bc0c686b705de168407187950dd620dc47e87450e9a0f6a055c783017a05e42d080af08f601941eb87570a06009c4fe856504b61e5437587d5050a109c0af8557089a02ac4de467390ea2b043f2838b123a0b9c3c188328acb1d5c1eb81810a0e09b452d857f0aae113438280890ed102be0bc85a10a0e02343f28ac115e2016c61a8b7713e620ec41f848b015e22144408672815f02f4560878315de010437588fd133a1d3452d8165035e0bb431f85fb046e02bc36043db894e2faa0f8c08d15de185c578804114de0e3c32b879d0a0e0c5430d81f103fa311a0f8c17911de23942d081f105de01cc3cd8285132a15944fb834f07b507c63f28ac111ca23bc05d838f186a27cc41d848b0dd62674253826d122626f4055891503e119b66078d270d4d154e3ee85528c9705944ce868d0c950f6e06283e1027d022e0458768867728241ed430387ae0c0a0ecc15506762f020aac4990302076209fc50701760e9c3ce804b0546244c2f5815f0f1e05540a6825d08ba04fa32bc4990c8119263ca82ee8c830f5c15545a5831a1c9a2b7c3d10c662672238c5e908e21f247bb455f920e195a2accd751816349c353408d95e2023456087db02f2107c09887fb0b4220ec039408d95e2023448387e5140e01945718837105220fc3d6817515821bac30d8ac70b4910be3aa87710e2a19b21edc7590d661902124c13f04b907f655e8957124102365038507062a1f4c1e282490ce60fcc55e895711c60f6c18a85070ce6255c5038abd11c62bc4440824907e60f143e48431050a107c43e85b5078a0c5412483f30a0e20c4217815f017e0b64578840307fa19cc3688181055615bc0fe808d0ab10f6e57582d307b515663b481aa8557060415540438ab219241ab855f00850fee0b6817307f520ce45f83d71395144e02d887b05d9086610c88b684772cec11d414995ea258c55e842b0292144a382c05b02ca074a22bc4570e0920be5758a930d3d04ce55e813283af016c0b281d68f1322bc60745d98b9617644578788904f1adc40748258f1218340244789981e1e22259c2b30a6212ca40aca2b0ad227f23fdca070b4227ca0cfc6b30ff5064e0cf81930ac51fe6377867c8f1335dc6bf87890ebd10de52f84368a0314041d5891a86573aec19545618bba15823e7c78d029a103a056ce2b0159043e719810e8d9b0f142718676815b02b41c986cd181502b67158aef1c8e0e4c19980ad1815072e43b81ca8f932af444088e889d7141c1e284ea8f6720c42f5410f8f0e043a3c4cd5f18151c4e5128a0313e910ae515896687f32bd428383d709d50e564aa8a5a8677060c2b1428d8eee1dc4536415b88760f140ad85090855070604781110219039e574871d0cf902c628383e1086102be073845d01e202c432880af01a6))) (q (q (ReplayFast.packedGroup 6 0x328468986a9169636843f98af1157a123473d88af019a1adc69382210d4a15540b48329133a20dc35d4035806a137c0be4035889a26ec01a848900820c7426d8b5f06362af402d89bb02a20b64182806f02ae06ec017403584c600d457783290c3600341d9829705b216743a8876900dd05a64578d13194218546458d27044218e425686650de61aa45a587f315e239ec75d8e911e1a38ac719810f1abe3a740cd87210bce0b6c391813f07aa0c7426d831b047e153c006805e827f344c55e8f4915d635d430687c918c608a2099c34d087a0f0c44440f58a920f0c28789ca81cb0d7c405810e81b304cc57a40d38a96031a066c0330f4e2bc2055c7e315dd0236575860d1aea303c6bf84ff1abe302a041c82f055e0392022c6b3017a22ec22e80c7048e17e2021c90f079d00ce57880430c2e00cc022808300b61cd404640438086185a046c23f1456122402083d103f207ec02d80ab075a186c43a899d017a154c1738bd3072a070423e81d70e9a0232055c23f07a207e40fd8b471456016c05e861b158e26740e082e7072a1d5c1f2847d03ae1dbc22682730ed102362fe876881072bc457580330c660f444ce40779916318c30a4071846e234a019c03315e101be02d895d0bf2091c2b1403380e20114019861715d6058c11f8513168e016c037895b12b22672037caeb00dd01c630b804395de1f6c50387a5120e1974416804312b625644ce404395de1f6c503854502ea1e944838ac10efa010a037cac102c61f9411f81d903b602f430d80c703821174339827b03d60e941b280f505ce09dc49a80d30f6900c60bf8030806700cc4ac895b133900ce30b806f0f3a011403786570fca2b045bb821b00ee38ac719829d1c7e391c3068c8b0c7222bc6938d2f18321bcc2ff865b0f0e36846898615194201046af862d1aea177c17587b706c61a94118803310da2f347438e9f0e421cec1bb8191032a10bc2c5819d00063d2403885070fca2b045bb87c1015e29bc26e8881086e237c5418a790a7e12142b9827511ae186c4ca8169010501c67bb80710c12121c73d85e480e33ddc2ef8bcd1d0e3a7c39d8eb51d220a9c20a85cd10a639ec202406f8c2e18346458639194212b440186f30bfe196c1b18033031e065419d821b0d4a1f940ce80ab1c5638cc3c382311a26349c4368615115e016c037830308f606041eb8e3f09f610447238d5f1aea0ccc2ef87b71b422f347438e9f0e4201c44ad8959133901c602d8181082235d41818e3f1abe3aec0c781950676344c693886d0c1a22bc39d8eb514d2173402d8181082235d41818e3f0e660f5c6af8ebb031e065419d8d131a4e21b40b6860d1e4222bc283802713123abc5198a731e5a1ce40468f77019a39ec5d8406f80de256c4ac899c80df00cc0c88195085e322c31c84ad10061bcc2ff865b06c6063c19d821b0d4a1f940ce80ab1c5638cc3c382311a26162c436816f15821f040378f771e923aec3f2860d14de2b046af807110ea186c1c58bd318a602f412d82e70e9a24243468a2d103e0362057cac10eba28140f240718c2a322c6508c2d1a4e22bc6d080708157281c48387ac811b06440ca842f033a1f9444081af0c3501c674886151942322c59d823b0bce1edc74e8721160615441538401179a35d41ee8e3e80df1f945608881011a314c05740338066195c3ce806f1c5601dc4ad8959133901be01986570fca2b0403782bf16ed01be022804100660e3c53784a70b0e0a7471f80c51942322c31c84ad10060a8c1ae8e331c8e183437985ff0cb617744578ac10cae349c23a8d5f0c5a35d46058da107261edc0328b3b179a3a1c74f83630eca08c43888f490c2a344c038873b12ae3ddc24385d700de3a42038c045008200cc1c78a6f094e161c1b1860d191618e465084ad10061bcc2ff865b0eca0a7471f80c505460d742ee8e330462391c4578ac10cae349c23a8d5f0c5a35d46058da107261edc388806516762f347438e9f0c2a344c39d8f4900de3a4403885d705ca121a038c36d0176167428387e51582195c6898da1053a38fc020806506ee349c537838f094e161c6af8f490c2a328430688af1916016c74881c30bae121c7bb888111be00f443d883b02d201c40c1807303a609940af891280e305e430d899d010625cc03840778f4a281c3f28ac1074a0d0441d862e80df02ec5378041071e129c1bf825f11ca0d6201eca6f17821c2c0c1848b12ba257c56e864908d500ce56080331c5601bc23d83d709f6009c09f85670b7100ce75d80450c1a322c31c8ca1095a200c37985ff0cb618543f2804106c629bc56088af0eca00cc1f182e507ae2ddc7a482031a26086c6938d751c661ad43c382311b42357c59d8c6306f20b6c74387b71d3e1c8473d8076806700cc01e847b0a0500f61b180450c1a322c31c84ad10061bcc2ff865b0eca3aec3f2804114de2b047a480ab03e2080c7bb8d13043635d46af8e330f0e08c401e88751256186c1c58bd318a602f41738179133a1d344848208827f063435b89e90d0e038c4ce883702ce21f2037ca070fca2b04037895b12b22672037c3a50b4a0d0441f8686807b3a4430a8ca1115e322c69385df0bce0b6c3db8e9d0e422c0c2a882a71b421002019c7e51582011409f802700660afc3be4033808a04fc02d818108b2118c560803310ea) (ReplayFast.packedGroup 6 0x6f416c803c816702cc3ac81950b26074a059ca61014602ec1d3859d071e2af40378183062e025c066888114c202ec1d3859d113606f40c880b3035f071c0e240cd8b26044c066403d809a0712010ca61014602ec1d3859d157a075c05180bb074e167430d88eb11ca2af45ba88810a7a01045308957100a2bac0ef8035004223941c780030c3e25cc48a822c8043008412e8271157a255c3f287c1015e220453086ed0a7a08343b4887b0dce212c01e81f70b6206dc0d881ae83af075c3ac81950b26074a0ebc0bb074e167403783170376143c2838b5283a71acc53087e51102266430d889b037a0a5c2bf8b71038b22ec12e41bb818a063413d843913ee0bca010c3a700420d0c13d800711ee11b421841af885e14fa0bac2d9031903462aa80d0827f06ec37640d790162e5a051cc8b0c7212b465088030de6054c6d087f30fca3aec39786151c7e35d45758abd1e923a445788e7b14c2220462981af0dda29e45418d2708ea1e241ce86a50bba03942aa8e9d0e3e06ec68988af0ffe38d4175874b14d2173405181830b6a150c12581bf12461214580822911fa282c06b81c481473a4473d8c8b0c7212b465088030de6054c6d087f30e5e18540d78d2708ea1e241ce86a50aaa38fc2ee80e51d3a1c7c5758d750fca2af4578888118a6298437681bb115e344c3ff8e3505d61d2c75d8a690b9a226c09f81af02ea01345758af1157a29843768a830fca2204629853d0f8202bc40f80bd00822984440889b0fca2af424481bd0afe055c28a81a904ba2454051413f82ea013424481bd0afe02f46458639095a328440186151a4e11d43c4839d11023aec6ba8aeb1a26145445787ff1abe097471a82eb0b3a04fc1d983ed1c5507167158bcc837f1d5430041bb957a1d6435985bb0e2614a43b8853e835f25bc4b6899c82eb1f9455e8af11102314c530889b15d61bb427b848905b205d41238771017a1d1c06385b50c42055a0bac881037a2af427b80bd0c3a05d405e87590e8a2dc418241758bf214a435b8a611102226c0de82d91102298455e81bb01f606ba0b7ce3f02522cbc2aa8e33017f30a4291402b86260e3c0208489034e02fc0154035806a185a0a8c6b3157a0542069c3130ee501be18980c5091217ac12c83c9031a051c1be4035806a220457840358c1601bc55e803515e2258c47484f709ae1f1a037c60b01a62af43f2833d006a016c57887e50d661d6405e8abd14c206f4037889b0afe12fc02284a3032a122c063858108b9034e30580d282071224207876307cd034e57880d314c2226c0de857f00b606441d380bb01f606341d3805b017603ec0c88a61113606f42bf816f02e9034e530889b037a15fc02d8abd0fca040c1d980a5017a0fb430d8aef0c3a0a5c0dd818316e222ec22e859f01a5040e02d81bf020602f20dfc05b037e03ec05e41bf80b630f45758a61113606f42bf81750d6e1ae40d78aef07da267441b86ba8377010424483a107620294421815717c608d406386cf0fd2245440c81bb0889040e61e8aeb14c2226c0de80fb037e091c2c9810307ce025c3d941bf83061f94530889b037a15fc55e863f06a6187430d82370eaa0a5c4c68b7113e60a4c53c8a831176092c242825d160223f401d89730472119454c41af8ed21f945308489008214544ae881912be09742de867d0006267414b87ab0fa9063e6c684fd1b15007e010801f051105e60b5816d166105a60b881731661005e00b8019051100d601a805b0e6a2bac0b487c915e105a601a80bb00b60e9c07d81690eb206542c98af1157a29840de889b0afe097445d887b0fca05e4550861b052d05a602d803502d20644578416995e200d405d805b074e03ec55e8a61037a226c2bf818f006a02ec02d83a701f6298444d81bd0afe1da40b4816e831f063c455845d09c106561238528832302ec53081bd113615fc06185eb106208040e281bf1121030e1d380bb012e030c22981c51175063e28a88bb10f614720c6c76901760e3c020848912be14540ab824882eb1da402d87e50ac6091c2fc823702f2186c430829716e208320b7caef00b602ec1d380fb14c2226c0de857f0ed2158c122823d031a0486530889b037a186c56385330d761e5c1c88315050a26542bb8435024105a605d838f091201043fa815709a100d630b803502d22af40c18150808b0f1416c804482d32bc401a81830fca2af40b48a61113606f42bf803503061f9455e805b017a05e430d82970a862dc441f88bb11fa11743a680cd018d05a6577832902f2186c14b883f13e1033612385fa806b185c01a406f957a298431e850512da267201acaf1006a2af4530863d0a0a25b44ce4035806a2bc43598abd02a205fa01acaf102ea00d455e8a61019a05bc19480bd12de00341d986ed0ea216742878515037a070c128803b00dd0336066805b15de38ac2448d5f02d105fe3ac86b300b61f9428381bd05b201145b8896f12da26720bac0cd00b61adc0ba816f15e105d65778e2b0912357c0b48af082df2af4194899d106e1aea0b4c00d191618e425686650de618546508d130d522d2c37086f5118a22bc6938597104a0fdc3b284cd1c661e1c1188ebb1d223c3428382d902ae36840cd85e705b61edc74e87210e4604fc11f80bd018d00d655e831b16be2bc401a8c8b0c7212b433286f30c2a)) (q (ReplayFast.packedGroup 6 0x3c340108f491d2236843f98b2f06be3a7438f87c5115e344c69381408057001c5778d13191622bc3e980631782349c50385b512b625645128a2d00423ddc7a486151d222bbc2f98e3f1aea2bac30689410dc21bdc1dc86f302a638a437f87090842303c6bf8049165e217c73d835f1d3a1c7c5788da1037e1fdc1ce8ca11c661ad43ff839306f63a1436a8e99090e02bc2f8400782422bac03180bd00422bd418a8507071e010416c83c509120c4c05f877508e617ec248802b0ed617ac0a586f104ba311c40e812d005a04ac29683f107fe285c0f4800715e102fe1898489071e02f43d780cd04ba145445d85eb038e030a039c85f017d018e689894119160ee437981531aea2bac30686e10dee22bc6938421181e35fc02483f7004238fc7a48e911cf6018c5778e290be604a4597855506be3a7438f815100c601ca0a8cf0d0c2e05062a38aef0be638a464583b90842303c6bf8f211c7e3ddc65086150d6a13fc7198e4706663a1413e837b1abe177a039caef140e1f4c57886b90d6e038c20f80ab00e6208c0a040638306008457a8121062a141c0a88af10242060c0108af514de018a0a8c2d9078a122403185150f1a13ac05e861706e2012c2298103012e051c0694063862a141c03140e59c7e1774072414995de281c35c86b70fca038c4ce868701562564410878082430efc6938e7b1a2625045788617194203cc379815315d618346ba88c50c2a322c3c48d7f00921b8437b83f7115e357c60584ff0d4a155471f85dd01ca04842a38ac11d7600847bb8f490bbe00f40df8135905604d40578f0c827f344c30b8ca101e618543c48d7f1cf6151c4578e3f1abe302c27f86a50bba03942aa8135007a349c2ef41359d223a7438f8e7b15e22b0475d8f4910563a143a58f0d1d32154461a8eaf145a28942f840d781ae01da090cd1312820b8437981531a4e060c35c86b70a8e2b0475d8d7515d6183437086f7115e38fc0108f771e922bc473d861701c6328430583691916303c3a786150d6a012427f83f70d4a177407285550e8a04845778e290be62674483816f02ce3c34039814110460a3a090ce911d3a1c7c73d8af10a8e22bc689860d0912357c28a85df007a20ac742874b1e1a3a642a88a6f11a630c201ac0410912099c5e34021806a00841ee861681630a6419340358fca00d457881490019019e05d845280af0fac2be403595e2220403386b3157a0a84010809b00ce2bc40de805f006a02f422988bb10f6015c4b7896d1339015e3598542806b019c57881bd14c2008401a8abd020a02f43f2805700a6186c30e80b1052e04fa082c7e518a5019e033861681f3000412088f8816714340b187cd00be1174112849f1175019e033802115e200d405e8881037a1f9402b805301631f9404d861b0c3a14cc14b866b00020904373406795e2153405e8021016222040de87e5047e2984286803500ae014c07c819100ce05d40598aee81f302c405183d50fca220404d8a61157a314c30d861d052e1bb437d870101f2186c30e82970eaa1d743a2853f144a150a07cc63f158e000412c876f0a3102c64408abd09ee14144b6899c81470f542264057847e164c02f809b0a1a0704381825d10c622ec14285208043015c0a880570042185c02c8759032a0ebc082809115e2128405e859307ce024c53089990c7a186c14b40578c162bac02b87c915e1024e1e282d680df0a0c4fb80bb00b20e8c250801102ee0f84058887305aa04d447b82f10b260bfc180823d0d960e1a02bc05700422bc4049806f0c1e048407c406f804201bc05d8059074603ec051412192de25b430940f986320ab4530828309422af44028bbb153e27dc392888702b2057c43982f307920bbc05c812707ea11cc38640a394c20a0c2508abd110213dc0de889b03220c4405180b880df02ec02c83a314c2220430b87a7032203ec037405780422bc404983a3050612840088315078a141c32f82d70e4a070c47b80570076141c1c88315055a0a0c25089f702ee313443982ff11a21fa41f783f504660692049ca6109422af430b8881037a226c02c83af052215fc45d815f08ba03e40908aef0062024c12c850500022672090c8810fca0fb430d861d1072210414b86bb0dcd024e018824e80432bac01087c915e100862ea80210c2d01ce35b809280df2bbc2448041071e0e9c0c6806f04d20c5c04b865101de1a02031c0bb074e0e3c0dd811100c60372010caf100422bbc5758073024222040c8c0bb074e1674530889b037a06442bf804d035d048653087d3157a0ca430e861b124a24c414b86ed0f52060c53c81bf0fd616d2039c07301760e9c2ce81210eb206542c981d2824300845778073016702ec1d3859d14c200d4440889b037a15fc05183e704ba15dc45d828510f614bc47540a3910202ec4308593046e08cc12382450bf2187409040739c7e2bac3068d75191618e437086f7095a328440186f302a6008471486ff15de17cc38487d30c2a2af47a48e911d76187430d830f1a4e344c45786a90d6a35fc3af84ff165e38cc42f8e4706661edc74e871f0e9629a42e6807304520dec6d08b3a80e7186c30e8297157a0ca426086e5106a01ca01ece351c8e13b2010caf1014602ec1d3859d004202cc01080a3157a060c5308957100a1f944408b7516e202ec1d3859d0322) (ReplayFast.packedGroup 6 0x213408a885d03b62bd42bc850b0d360e9c18a83c5087605ec330842302720c1c32686ca8167008457a800701a2185c1e283910a16042c11f809b074e05ec059891881a3182c75d8e911cf638fc0048aef0be636847148d1312821b8430b8ca101e61bcc37a85410e12155430a8c8b0d522d2c3f98b2f06be3a7438f88c501a216bc7868723158222bc0108f771e92357c22b8e331a4e30b40cd839306f619ba069cbdb133903460038ebb15de17cc7148021115e38fc7bb854701a20ccc7238e331abe115a068ce911d3a1c7c5778af1120e2b0473d87d31e9220ac742874b1e1a3a642a8841f0f963abc098877b180d032e00b8ae280130024065802115ea001c3f283151456142c04d8607074e185c16688ea8197182c6d08d5f00122bc473d80cb1d2239ec6d08d131282322c1dc86f31abe1e843f98363115e35a45788617118a115c352855501ca3a7438f86151942010475d8009091238fc0108f771e92018c7868d270e46066c01e8e850e963a6453489b701d63c545198eaf115a2e643b480d103061022065cd771d22344c4a08c8b07721bcc3d087f3115e001c6b48617118a115c0728e9d013608fc65087e5158210ac75d8a2b00422bd41ea8f771e920f1410881fb002e02f44ff861b0c3a26742c980f90d0e119c1158d270a9e38ac603801f0825005e1d9870300a624b2004c02115ea0f14003816309120f54285823f0136002418a831301a603142c8863503f612dc24d821d122a1e3438e86750cee053411b875b059e1dac06540098c2e182c003816300422bd408f87491a2625041ea850b05b208fc00b89f91abe0b2465080f30f42196c10d8da10d321a9473d855501ca2bc40fd809b042635dc75d85471c7e3ddc7a488c5100200240948743017a186c30e859318862e7459d867d007a20ac78681ef0b4216d2094c02115ea001c1ea850b05b2058c11f8017023e1d240fd8af10012344c4628c8b1282357c1648ca101e61e8432d8da10d3235dc7bb80bd101e164c3aa875d188604fa004c3c50a161adc35c854f01c6099c0048890823f185c3058e7b15e2368468989410042001c57a850b05b2005c4fc8d5f0592328407987a10fe61a646b48ebb0a8e22bc71f8f771e923a4464588c50c2a115c35280e50aaa3a7408f81bf1a4e066c01e8134823f3a4473d8d131282357c16480f30f421fcc34c86a50aaa1c7c0208af1091222bc0108f771e92060c693819b007a3a143a58e990aa23abc05fc8ad017d005e0108007013608fc57a83c502c6142c16c848907aa185c00b84eb071207ec094802115ea0f141c481fb09d613c428582d907aa07fc0bd811e8253084c278823f078a142c16c83d5023e02cc0ad8281005d047e11f81630912010422e802f10621984133889107e60fc41d083b1023e08cc3b5401786360c742f58157005d001e003801702431acc20440eb91fe27e43fe40178c16185c5608e911cf6344c4a08c8b0772368436386f302a61fcc00b8e290eca155471f8b2f15de17cc1af8e9d0e3e001c2d78f0d115e2314607839d1c66391c199874b07d21854650802115d618346ba8f771e92349c3ff837b0d2210544db88ff1e2a357c20240d7854600d205fc76901a101ce0f680d0802f368469386171d2239ec689894119160ee437981530fe61b1c4578421181e0e74352855501ca3a7438f8aeb000e01cc0208489017e3c3471f860d1aea357c6058b3b007a1d2c1f48ac115e200847bb8f4919420e9c05d86150b3a005c71585f3172e1a4436a8415136e23fc78a86a317321da40688183081103467528ea711b614544af895d1736000c23540179cf62bc471f8e9108861a4436a8415136e23fc78a86a3080a3a94753801702f20d5205fcac10fca10ac57883d1133901ce00380730d661022039caeb000e349c6d08d13128222bc75d8d7500423ddc7488af11cf6185c65080f30de61b1c0a987f306d2303c1ce86a501ca155474e871f0c16322c30a87ff1c6a0bac3a58a690b9a2b0430586171942368475d860d1e92018c69388af1a2638fc64586150ffe357c01e8e8501ae11ba031c7e5158210ac1e8899c805b1d640b6817301d5001e30b806315de01cc0038a0f0d661d6401083a715ea0f1428382d915de1f4c05e859d158218fc2518247117600b2039ce3f1b4235d4575860d08321b8437b80631c52150457785f30e12001c0108f771e923aec5608617077e01246458d271e1a12b433284750a8e1bcc3c48153073a1fcc2ee8e3300e5018e5788063017e008457a8aeb000e030a066c6a501ca0342061c759017a0f1428382d90d662b043f286170bf21ebc123877711d6164c100825d0aee056445d82850f9a21ec24f84a3108e16dc4288a0d00b61d84063867d022e04540a68a17081d02fe031854700423c3457584191b42001c35987591e423ddc7a48ebb15821f9430b83bf0bf206fc3898c8b1a4e087c25684750cca1e243798b4b073a1fcc35280718eee2b043ac8e9115e239ec07285551d3a1c7c391872d0c863d0479689b714d23acc2d487850be22044242828d0c8d018e0038049958226642c785ec800f001c305402d8b260972003cac1000d00ae5378af509d60ff420181a90ed601c42e340079c7e35d4575860d1a26250437086f719160ee43798153000e38a437f8aef0be61c2473d85550056)))) (q (q (ReplayFast.packedGroup 6 0x1b4428384990a020db415d82b90f5e10941a387d681333aec5198f151e5e1cac693831e812f3c8404b831500c5025e6d08ebb0c1629a4645893b0d5e28cc59d837b152d018e2bf818106de11e405d836d00ce167404b81c300c501c6025800715ea0a0c1eb85070932060423c86d10f8a0ebc0c4815f028e10cc0d584390ed2167405e404b95e22bbc025800703022bd40b0836f0a620f5c2838617047e026c05e861b0c3a032c4a98071076629bc343868d15de1e9450380990b42263c21e888880e3001c0c0836f00962bd457780c30c2e08fc4fc8531017a164c5cd8e910be638fc6d08e291a2625043708ca101e61bcc37a85410e1218543058c8b0d522d2c3f98b2f10be1c3c75d8f0d0e4623142a388af1eee01c46af8e33082e00c453489b70e6239ec7428e991d5e28cc78a8f2f11822e8c79e87410e7a1b541bd8d270335032e18e8a110195030e1ee86168097001c57a804b019a11a43c8404b9c5236840038af515e22bbc06186170c2a344c65080f30a62182c64586a9073a38cc71f89410de6054c3f98b2f082e00c47488e7b0dc235d4575860d0dee15042f987090aaa0d7c74e871f1d7629a42e68e851d32187430d854713f23ddc0258aef008617cc483860d1d7638a44578d131b423a442d0856f051e05242b38f2110b206fc5168d270e5a17c46af831f0bca3abc3518652809738a46d0800715ea2bc457780c30c2e18546898ca101e614c43058c8b0d520e747198e3f12821bcc0a987f3165e105c0188e911cf61b846ba8aeb0c1a1bdc2a085f30e1215541af8e9d0e3e3aec53485cd118a02f40c084790a8e149429589f90a0e22bc7bb8f0d0096187430d8aef1d2205346af8c0b16760dec3488a3312763c844ff877f08a9012e0d581e103ba0d1c02583a1142e081a061caf50f8a2bc402ac00700aa030c066c4d302fa1132061c283075e0164003849908d20bc405e859d03020dbc23c87a30a4a14ac1eb8507136a0ce463089e501fe03bc04e8af9035604744558247028e0b5c24b82370a36049c4ff8827135224d431740c18762246a021caaf0085027e51a893a81332bbc5608149013101f631983d1133901ce1d980d480e3357c22b406f808201ca031c1ab028e1d4a010c6b3141e2052004c25907ca05140a1400780c60024003802115ea141c25087590f8a0164022406380120482018ce91006100260048616806f0bfc2c44009800e002404f80bc8013002430b40318e96004474e402f9d221c7c74e8e7b021d004636980e10f6d0026560800880170be432240098c162bc46898ca101e6368445788c5181e0e740048c8b0c2a002c003800900222bbc3e9842b08121ae40718bdb05de186a008c059075e02ec07d829d0082122420481830a2a112c2f1876d0c45002e689894101e61bcc0a98da10fe61b1c352800714362bac3068d75115e00847bb8d270ffe38d43c3885f00c63c343f2842b1d76286c4578d131e923a446af837906661edc74e871f0e961c8c53489b701d63c545198691080238ac05980d311cd0026305800700422bd40048011005e002c578402f80422bd400380111d76286c6898941194203cc37981531b421fcc3638615191623143c4839d0d4a00247148e330f0e217c5778aeb0c1a22bc7bb8f491e1a151c73d81251676357c2ac40118a0e0c54156806e80172bbc50387a50292241c1968c3480131e8c2838283094200441d78059053600c417883e1089a197c5d34007801200bc57783990c1600bc5778009004201c44fc80070d6638a43ac81a11c7e17cc6d08af513f2349c0058c8b0c7234bc33286f30dea1504384876707c6283c3e986b309460b4c285816313963ddc7a48475047e026c3c480bd1696164c01b87f31d762cbc30d861d10be1fec786854707ce148c01f81c106660ecc02d8e47018238cc42a8d5f0ba6115a038c60b001201c456086b30eb20682038cc8b0c721b8400381631e4200240178aef141e1f4c2f98e290d6636840108af50a1638fc7bb8f491d2212b411f8ac110061d9c2518d270de60f8c4e582d3017a186c30e84750b261fec3c48c431e1a151c45d82011cf62e6c19540378a5a149c1d38658805f2bc41df80c300422bd40038163019a27e400486b3005e01242fb811a805f008457a83c5000e142c16c80cd00121d6430b823f013602f42c9802f0c2e322c31c84ad1942200c37986150a8e368469384750f122d2c3f98070805f14d43e3891103f612f45ce807d0cfa11743448037005d030e004812080932bd402480c2819b182c004812100121acc0668ac10bed03366458639000e008457a83c51abe0b2473d854702c6142c16c836300121d646d08f771e923a4465084ad047e026c273861515821f944018ebb0f4235a43f980710a6a18a448880bd03f626640248593002e310c5ce84c70cfa03343448ea702163a9445683250735042e07186cd113a23f2038c7e500121acc56087131d76357c790836319161d646d080071c7e00847bb8f49009206fc016863f13323c3469387770dde1a9c33e868901c6041453688b516621c2403888af08ad03e67158aef1c7e3a947538b990cf2236c729822681a338fc5e6807702d20a2a059c61d0d0d002600480b301a2185c5778a2b00422bd418a87d3000e142c39a810b047e026c30383a70176016c0298919050e) (q (ReplayFast.packedGroup 6 0x29bc03e88bb0afe11745d78915008a1acc3f280bd08fe013458d82b700820cfc09d80df01c6029401f40979d2236840038af500462bac1298ca10b9627e46938d2f10061bcc0a987f3043e0244298886f191611d43c4839d0d4a39ec2aa806b01ca3a7438f8e3f0bba11dc2a38ebb0c1a35d42838f771e1a1c8c6af8071167638d417580311d0a29a474c86b30fca02f415b82470eee01ec2cd8f21115a027a03fc47d04c101ee3ac861b0d6606fc4cc8a2b13fe13d40cf81f301c6283403f8c53103e29b449a807b154619f453d889f029a199c21e840681232bac011809115e22bbc50a86930eb21f4457d80aa81232bc4786854715ea27e45758023043e368400382531942172c6938d2f10061bcc0a987f31c521d94577853113323aec3068d751eee3a440358e3f0be62cbc305885f191611d43c4839d1c6600bc20b8723006229a40488a330d220dec59d8d5f00e1024649d80211e41022633e82dd0dde1ac42fc4065813608fc57a850b000e1d5c011875909ca01943ac8001042e053433e86ef0c362932032c76f00ca096203fc9ff0d2e267203ec3d10d2a2672038c475100101be57a8999047e1d642b6878d00de19f4073863b0dde087448a85bd101e05742e288570d6101be48383cd029a1a240a180e3133a00043cb825900fe313a032c15d001e0874025c14d01cd0096016875915e605ac0b885c30e3211ac56f86c3099100863e8861b0041008e0038af507ae008c3ab802508f60194003802315ea12643ab8025013608fc0b185070a561494037800700460094025406f8f8e19ac48884d30cc2004c1d081370969019628182a5060e028a025caf50a4a14ac3ab847b07ae0604051804b054a0982025caf50146058404d823f02c6141c3b78259010e08742e280890f1a1c7448a83470fbd009630b8da11a2625040118d5f0592054c3f9854715d618346ba800715ea12643208ebb08f601041b18507030222bc7bb8e91194218543ab80f31ad20e7435280651b42008c6af8d13194203cc6b4839d15d618344578d75000e2bd424c864100aa302c59d8e3512820b240a987f3004a38fc2ee82eb00623aec5348e9106c61a9411880111d3a1c7c2e6804b1c560604292847b0a562bc403785471eee182c73d8e851d323abc5198a730e6201c4786807d0ca61cf403b86d480cb17042818e3f15e239ec02a85dd0c1603942aa8c0b19163a7459d871f1c6a0bac0188e8514d23a642e6806515d6001c578860b191639ec30a8d5f03020dbc2a3860d1aea3aec4578d131b423a442f982c30c8a2e6c7578a3314e61cc4048856f0ca61cf436a8d27172d024653987310be62bac3068d751a2636847868f151e5e1cac39e86d51a4e2e5a032ce2b0182025c0198065179a1a4436a8a3314e61cc4048844d034e08d4037873d0ca63c5c7978f411a4e17842384091800e126457a85070182060423d850315e2009c2e086410fca01045f18ebb1eee0fe4278840300de06ac39e81e1068e194c1a880910161025e003849915ea141c060847b0a061d5c2a3818100822f8c1eb8f0d136e1cc404b844d02fa069c0a384c309b208d40818207058a0af41a48098812f3c3473d8af1000e060457a85c11c7e010423d8be30932190475d83d71eee3a441fc8ab509e20c2c0378bcd1d5e025a04cc3a10781025e36a8a330e7a3c54135407194e61cc44fc8aeb0c1a35d47bb8da11e2a3cbc7a08ba31e7a1d0439e80770da9012e003818115ea1494011847b15d614ac578806f1d2236846af8d13194203cc6b4839d12820b240a987f3004a38fc2ee83630d4a17cc42f870f0932190430a85470c1a35d475d88af1eee182c6458559167638d4175803114d217340258da10046357c6898ca101e635a41ce8aeb0c1a22bc0038af50932190430a81810a561494578860b1916156459d8e3512820b240a987f3004a38fc2ee82eb006211ec0378e9106c61a942f9885f0e1e3aec53485cd13f2151c6ba8f770ade3c344db87311cf63a1474c8eaf14663c547978f4117463cf43a0873d0daa349c5cb404b9e421cb40258a330ca61cf473d86d51a4e2e5a02acca11a4e0da2025cc8b15d618346ba8d131b423a443488d27172d009657880548047185c003802315de012c1ee8af50a0e1264121809b047e058c1eb81810da20584578802501960fe455a8383017a13c400b8287154a06b40aa82d30b06016c097402b9e4224ea011c61700962bc45778907000e1b4423c87d315d6008c5038a6f0f4a1f2c1478b9f0b7e06a42e185a3094e0aa401583610166284441086eb1339008e025800715823a446d08e291a2625043708d7515d6183437b854100e238fc57785f30e1239ec2aa8ca101e61bcc0a987f3165e0d7c74e871f0c2a2bc4368854715ea0f5c2838f771e1a357c6b4839d1c66105c0188e8507d23a6404b89ff0096001c5158ac115e21b4457a8aef0fa62bac3bf8099062a0c6c18e8a1115c6314c06980bd158e0ecc498826d0d4227f440b81bf04b2282c2b98023103e29ec55b82af0cf50266577804b00e23a446d08e291a2625043708d7515d6183437b85411c7e17cc3848e7b0aaa328407986f302a61fcc597835f1d3a1c7c78680071abe35a41ce8e33082e00c41f48af50c2a151c4578f7707f213c41df8c8b0d5e2cec1bd8691082a26dc39880990302) (ReplayFast.packedGroup 6 0x5e6bb88af0246357c00b402782ca1d5c1368aeb0a0e1d24226859301361dbc33e8213054a099c58b8b9c804727844f788470f620bba010caeb1aea18343ec40179a4e318c2068d8b1b1a063c5e687371661005671f8ca10726206c357401390e2213c14286be801b2bbc5078096800f22d45794003800e000c1f183d70e522bc2001caf1000e06040038003002e00840098abf0c2e00340b184990a1a272c45d845d110200fc57784770c6e00543f28ad1050a235405e8023004e03540bf82fc802b2bc40098007157e00544408022807f2b8c1d980bd01a900860108af0806308fc04d80bb00610086003802107c60f5c3944031874e11040844021801a000c003850d1112005c00980bd04fe008200bc013157a005a015c3c30302058c3b788cb01da022c0d64021847e080200bc617002e2bbc57880210026220400380150e5214144b6899c8043001c0c0847900822f8c3ab800d000614341e1857f02ae08fc0b187cd093222ec1ec82430042028c3b788cb07aa285c4dd83a103c5005e00680030a1a001c1e1857f093222ec04d8067030211e40ab801315e20ca405e8072801b2bc400988690019000e5788003002609fc0098abd0006001c009801711021f940158c53005e2664530875915d61acc29480bd032a1f2430d81bf0eee166c14b859d0dda0ecc53c86210b0a27f451284848057004c0038881098a008a00bc02f15d6000c009802b000e2bbc4408ae3076602f42ce80170eb206542cd402f8a1e141c479402b80560e9c05d859d0006001c0098a610eb20654440834a8057001c1d380bb0b3a000c00987590a0e00340ca859a80472eec341400380262af430b800315e20086009888109ee14144b6899c80072bc40038aeb0046000c00984990c8211ec28187e511020414013802112ae0b044fe81b28043001c009802100060604011850707ae1264320847b0a0600ac7158da1115e344c65080f300aa303c1ce89410de6054c3f983630d4a0c0c71f85dd1c6608c40178ebb0c1601047908aeb0c1a35d47488f0d0a8e15fc391872d1abe302c59d8393006229a44db8f2d1e8239ec7428e99013e28cc78a84830bd213cc1db8c030bb61cfc01f86d5017e1cf201fce2b1aea3684068402b85860ca405e86450766167439982508007185c578800700560f0c3f2818108f20dbc577802115d6004c5308881120e0ca405e889b0fc20ecc2ce857f0dda09743b488ab1506000c01d895f046e0414345846b0b661e7c403402b95e2185c00380130042008c53083a70176167401586d10786141c18a8062805722040c0836f0786226c458834b04a2091c565886080472bc4003801313f2005427b87e080432bc400987c915d5005e5438a610dda25a4067899c80272bc430b802b15ea001c11f809b00261d5c025800700261d5c015801700461d6404d8af507ae141c01f8020809701d429a866b03f611f4226826080432bd41eb8381070601fc183401395ea141c00384990056005c121809b047e058c57780130056001c011818b01362bd41eb85070eb200fc0158017000e2bd41eb818b15de1f4404d83810706138c49683a70041004e08d853501960fe400381630236026c11f8535019613c40c5809b047e01d40fd85350a0e058c1098007093219ac496828100260e8433f87e901ee029c35e403f863611343b7800f0096073200bc02b013608fc57a8007002e1d5c037802b0136001c57a83d70a0e008c3ac803f09a612ec0e680650d26039a01fc02315ea001c4cc87570056026c1eb85070eb200fc1eb87590f1a12f40e6871d01ce0a540a68689122a16f40a1825b0b8a215a01fc08700ca1dbc349803e80df01d429a866b09a607ec23e8260802f2bd400385310a4a14ac015809b047e008c0b183d70a0e12643ac8aef00f62bbc015800715ea008c0c5809b0a0e1d6400b84d3089a07340258662802f00ac0038af50046062c2988999013608fc283875900de07e40fd80170d0e1ab434487f9056d01ee03a8535042607ec4cc80170d0e1a2405e867d0b260a1c1118b9d04f60ed42c1403f80020222015c61715e22bac011800701222bd42628757007e0f5c28384990eb211dc3f2802b06360c7422683cb02be18ac56087d70d6602f401389990bf2186c09e82470eee01ec45d857f084e117419785c8805702647158da11942172c5758023000e024457a84c51a4e34bc401803f07ae357c6b4839d1c6601ac71f86f302a61fcc597802d0eb20fe43c686271662391c19980311cf60d8c3b28555005e3aec53485cd0fca11dc2a3860d1aea12647bb8e91158221bc645807116762f3434886d5146629cc398802b00fa22ec60b82b080571d6435985f90eee2b042a38f0d00f600aa04fce910d223abc4568b9903ce03e204cc00701222bd4262809f110a2b8c1d98098813f001c0488af5098a00fc3f28aeb07f21e34010c023000e01ac01687590c4e12c457a850709321acc56080990bf226641d980210d0e011419f805b13b6212a048caf501222bbc578831514222b8c49983b301332bd428380230eb2001c3598ac1017a17e44cc859d048e00842cd409181222bc204bcaef120e1ef2048c007007e0fe457780230f1a1d645758627005a241c3e98a0f15e500fe578800715ea008c5758253012227e44cc83d70a0e12643ac886f012e))) (q (q (ReplayFast.packedGroup 6 0x2bac001892b15e221d456087e5017a1acc3058009037a241c50785cf0946003402683e7000e0f9c3ac848900820e3c016857b010e12240d1819706fa0832043c2cf095e04645be85a7126a2eaa003c02d000e00943c6885b1672102c49a8100801b2bc456080031256173c35987e5141e128c00483910eb22bac04f861b0c3a295c43a80bd0c1606f404b8087001a0d9c1b8835b01d22ad424e84cf032e066406d400d820e04642d3802d0019021e57880030eb2021c08c85a7005a003204ccaf11582000c49583a70b9d025e56086b3013e025c04c836706e203a407e8ab5059e12740cb84ce812f12243598ac1010e125408980f105da064c04b409f848e18fa04cc48905da064c083815906fa116a04bc15918bd017e3f787ed0c362942028c23f00be164c12e815b11760a1419a887b039230f201bc25d00a200da04ac4d506d5024e2508093075e16741f34091847e07e43b789bb00a60702046c5cb0de619b45a5408b80de0e12044cd751afe2bac30684ff1abe2002043c6b3017a021c0864017915e005a022c5070089021e1238062810701ec5ff407f9c7e1c24405876480fb3abc351407b936e1cc203cc9b71e5d01d637086f480e73ddc36d40719eee1b7a037cf770db901b610a80f480ab118402a40678eb20fea032c52d0a0100b60168ae880c717e4576405d8ac2039202bc3b90d5101560e881c107660722015c509078a222436882bb057210e4015400795de1f4c507802d000d013e5158aa11792211a021c0430b862cc2021c17902d2245c235820508761f3a01acda115d618346ba8b3b1abe302c693836880672bac549808280632bbc1ea803504b1005e1c68c1880132bc40048017129e000c02a8630802f182c578801715de000c0048032805f110425080a102b2229a00bc61715e2000c00b8031053a036405d83a900160eec02185270a5a01642508283005e1674178825d05ea0bdc0ac844f088e10a2021c00315e2036400b82ad095209b41c5899c8063185c0018af1071600c435b899c8063000c578803115de2b0400487d3140e0e2c4f9895b133900fe03487c3016900c63f28af100060e2c018861b05dd00c601f80170006036456080430a5a149c3c1803105a60f12021c01700060364273803f8f8a00245788003007e00cc577403f9a4e00245788003071600fc001800915e200ca01fc61b05ce00245d9800315e22bac30d8e3f191611d44578639095a306401f8e2b1c66391c6ba860d0de61954607802106c61a942ee8231002e01041c780bb0c2a32840fe8ac10c1229bc7a48d5f06fe129c0388b3106660044388861d0b422ddc6898da11abe3ddc6458b3b179a3a1c74f873b090e39ec2f240338716267430d895b006500fe457808c80671f945608a070682013c2da400f87be06e2004c0170012000c29880d88013000c06c83d70da2015c00b80030566002401987bb125628ac2974009802e0ae401f856b017612640b1850905a6272c01587f115e2005c0218057140e0ae42b58499007e058c28489cb00121d64349800f0aea2bec1e3402b864600aa021c043002d015e00b804315dd003e24c850902c61ee415d82b900ba0c84007805680bb1a4c53785090926204c09940438006195c06c4029830208fc014403f80062bac5608af1007e2bd45448778807f005c578841b0cae2bbc3e98a0715de29bc575800310ea241c30d80430abe02ac117861d10b216fc15a869d007d00ce3058032809f1ae401f4017802e000c1d68af0807f223c3cc825a80472bac0b18536802f005c00186b70bde2bc200bc7e50c16322c69386391a5e199401f8aeb0006008c5608bc11c56193c30a88af039e28ac71f861b144a185c30e8ca108ea16842ec85b50bea1d945978a051a26053c719823115e239ec43a860918a603943888003004600fc57581cf0bde1a343048a6f1c56349c6bb8615115e053c71986b51c7e2b047a48ebb1b420e4c7428e9f002e3acc2a88f770a3e14e43aa85f9041e16ca01fc03f0d6e000c2f78af0807f008c56081bf00061f9461a861b144a28b45788875015e0614247861d14fa1c6c37c85a113e625f2011c00301b22bbc3ab803f09320f5c0c0802300b20174001804f0d6e1ae44478af10c36247202ecaeb02c6142411f827903721dbc10c404f83022bbc23d8023077e0a7c001806500c5008e01f800312561f94011852b0a4a013c01180030c3624ac033846913d20bbc35b86b9030e222c12b806e809f12641eb8aeb02c614244e58aa7050a08fc577847b03021d5c02784110a2e18940fd81f90ede016c0f0806900ba11f4054884f00da01e2004caeb047e14240b18181093219ac3b7808f012a0864004897a80db0c24036406f926a1efa033c02315de060423d8003077e11a40318065800608dc578887517a602f43a687590df9018e2fc8af1071626743468b050dd219f2011c03f03022bbc23d800307ae186c4958757093213ec15280230c1600ca011c02300c6000c032826d0bde2bc2032caef07ae11ec27d82a50eae09641df8003086e0104032823715e221d40da86f108a101962fc8af1071626743468b050dd219f2031caeb047e1dbc064404b926a061a01fc003009600fc0e7404b95d618cc578804a80ab186c2a9404b98d6107201fcaf107a2267400181810c662bac208805b05bd) (ReplayFast.packedGroup 6 0x1041698509007e0f9a009c00b000e003c0148163047e1264578800310ea06f456080bb002614c4015401395ea1ca438b877914c2144425289db00da04ec1428054801f3c840048547001e3aec786800315e218243058c8b1582002c24685d11c5632842e58d1301e61bcc0a9861500ae00843b28aeb118a022471987870462368430688af1aea357c6058b3b0bce13b400887110e461cb430d861d14ae368464585471e423c346318e87041639ec009400d801a1662007caf100062bac30d883d0c1a32842e5800b1a2603cc37981531aea01d445780070932002443a81bd0a8e3c8456086150c123c3425982ab1c7e2bbc714860b0be61bfc64588c50c3a1c2402b82cb011239ec52b8da11c6603942aa8d27082e1c446af84010bca3a14371807d0416180c78a8c3307d201ec24188c1001d002e003849915e2000c43a81bd017a186c30e82fb0016058c1698509154e272c21d845d0031002e003800315e201ac495800910ea06f40058ae306c62b0430d861d1c563aec65085cb0c2a182c64580170de638fc2a38f210c123c345758d7502a6295c4578da10cda0e743f98d270bba38cc03f8475046239ec07287110e461cb43068e2b15de1d642a38f211e1a357c0168c0b015a010c00a4019866a035200acb3b1d0a2f3410580138dc629a451a87e71e2a3d04241800f80e217a4045400b95e2000c43a800708f2002c003847915e21f9424c800310ea06f441e82ab11ca2bbc507802480172bac4cc861b05f60f5429880230ea6140a003c617017a001c2ce83af001500360888ac110ea182c2e88bd315de2434244804101ba011c52582e905a1002e00381111692007430a8ca11582000c5788875001224ac3f2860b017a322c00b88af1cf6002c3f2800315e221d449580bd0c16001c088826f001a023c11f855b1496016c029836d06ce0dc41ad808101ba245403081bd02c6138c28681cd00d220f40098031012212c40008685133900363f2800315e22b0405e80070222007400a82df0856132c02d800f018e00345778247105e0c3200ac00915e2000c575883d072221d405e860b000e04440de8015000e02f404c859c802b2bbc06b838f09120b3c062808101ba08cc12c8047028e057c0be8a4b073e0eac1038a1709721f32005c5d117a6186c30e8aef121a0bec1b180410b3e020406e8915008e357c6d0808d1ad21fcc03f8555001608fc1ea855b00b6014c1e982590026000413381630a1226745aa80690ce20c32005cda11abe2b042e88e2b0fca187430d887517a63aec3058c8b12563d243048f0d15d615641ce8a571676039471982eb0e223a14391820b14d2002c3dd8a2b085627fc2db899d030e1e4c451820480173c3479085470105001e560800315e221d40038af50e5214144b6899c800f000c5788009000e002c1ee8ac110ea0b7c49587e50f7628ac215805b099616dc007873517a6186c4ce861d009e24243028357049a16542558336801b000c578800f15de0104244838f0ca224d40e5899c80172bc40018aeb000e21d400481bd002a2b0443a87e5085602f40078aef09120104005800d07ce13c4277801917a6267420481cb0e8a24d44528b7c80332bbc250805907520e3c032829d0f160bd417b844e802b001c0018a9315822bc443a892b0fca1eec21584cb0c22003c57784890082112400a8af1000621d4549892b0f7618443f284cb001e2bbc22480410912186c1c7861d0ca215a4025401597a62674486880d0395003e1a2899c800f000c5788875037a001c11f81630a120054250800f0a7609e405c80b70bd6021200ac00315e2001c49587e510ea06f405e8050800f00545778af1000621d40de83ad017a0e4400384a100ca00bc11e80390032006c01d8645060200dc1718094807302f40498006805f128403283a900b20e4457586ab020e02740898115022e00bc28784f909aa0dd455284810e3a10fc01c400780062bc4304801515de17cc65085cb000e344c07986f302a601d471486ff0c2a182c645805700421d9471f8b2f10be35d46bf8aeb0c1a22bc30d8ac10c3a349c35a84ff1c66391c20b87b70e22295c0048f211e92368471f8e290c1a151c4578f0d0ffe0dec743820b07d21cb4039838500de1b647a087e70c06357c39d4015817a00540058092802b32842e580071a2603cc37981530012357c6b480211aea35fc575860d0c2a000c578860b19161abc27f8e3f0bba0d8c352861b0a8e3c845608f490c123c3400a8ca10b96001c68980f30de6054c0048d5f1ad200846ba8d7f15d6183430a800315e2182c64586af09fe38fc2ee83630d4a2b0430d85471e4222bc7a486091e1a17cc30e885f14ae368459d8e7b007a0174742871104160fa43968073070a01bc36c8f410fce180c3718d27172d00567158e331c8e08c46d080151cf61edc742871104160fa4396861d14ae01cc1c2806f0db23d043f3860318c61b8a003c759000e01642508044801b122412a4007800e000c49587e515e221d40de80bd00a1001e001892b15e221d456087e5017a1acc3898759001206f4575809f000e2bbc244800d000e2bbc5608aeb15e2000c30d861d14ae0122006c10517a6243448481d5001a01043ac8af1032e06fc03184af0eee2a8a006c00d009a19f40a686c506fa128c106400d8912064c36b8562800f)) (q (ReplayFast.packedGroup 4 0x2bc443a87e50f7628ac2e88bd3017a0154577890d091200340038af100122b0400185d115de1d5c00589ff017a001411f8331079a1d6400780010d12009c54a4001800608fc198899d00021dbc04d8210801b0604020851503ea132c2d586450eda2d52004c007000a000c005833109660b7c02d8734800b001c578800b15d60014007847903021454560800310ea17445e980bd15de2434020800d000a3aec0048f0d00062bc43048ca10b96001c0058aeb001e344c07986f302a618543058c8b00ae0084560848d118a022435285d11c5638cc3c38231115e00d42f384ed00221c443918d5f1b4221d4549892b0f7618443f280bd145611e40c085150c1a35d41638e3f05be16dc02d855d1a4e01dc743820b14d201ec009873b146a3c5403c88c100e20e1403785e91e7a1d0473d8bb08027007c598845d0d3e091c063400f80062a4c43a806b00be13d426582df133a24ac3dd8bd3033a072c4b287930c22228c452806704bd0016005800315d62a4c5788331000e21d405d847909660b7c49587bb00b61844298850306da00cc002400b801e004c00a8007001611e40c0851515e2000c43a81bd001e126441e82d30872117455380bd00310056003802902c608fc24c8af1000621d40de8ac10c1617445e9861b017a1874577890d05f6) (ReplayFast.packedGroup 0 0x5748ae715da185c0048005047e002c56080070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080080000004400008000000000000a00090000004102000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080080000004400008000000000000a00090000004102000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080080000004400008000000000000a00090000004102000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 52, 58, 84, 87, 101, 103, 155, 174, 178, 207, 219, 235] 0x800080080000004400008000000000000a00090000004102000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
