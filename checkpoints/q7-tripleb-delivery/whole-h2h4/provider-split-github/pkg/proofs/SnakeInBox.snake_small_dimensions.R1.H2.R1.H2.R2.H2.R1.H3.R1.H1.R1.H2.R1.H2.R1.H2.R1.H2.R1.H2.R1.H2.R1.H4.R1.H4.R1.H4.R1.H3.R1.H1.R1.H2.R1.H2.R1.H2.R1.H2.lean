import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a453889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622bc54831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4781f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xbbd702de)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2d452835) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844e891) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xcad8e240)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xea1942a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13e2744d81b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc357f2fc)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x2022043c841) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722d41c835)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10416f) (leaf 0xd259d338)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x102145) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5602c)) (.fork (leaf 0x1622b448831) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239c63867)) (.fork (leaf 0x17a2844e895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f636c6585b)) (.fork (leaf 0x16626c49883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2cc53837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4d88b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc758723e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb6d66234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0xd5da4346)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae34c63897)) (.fork (leaf 0x1962ac45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128649276))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbdd742e6)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1a233c668cb)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc59897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15629c51883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x121892)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de39c578a7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11f80e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544a855)) (.fork (leaf 0x18622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xee1d439853) (leaf 0xd45a1246)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2b45582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846c8d1)) (.fork (leaf 0x13e2744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11e80c)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb0d5a2b2)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2644a893) (leaf 0x106605262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x140850))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd0d9a244)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e43b875) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2ec5683d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f891) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x120810)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd7da8248)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439865) (leaf 0x12589a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1722a452889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be35c698c7)) (.fork (leaf 0x19623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc48831) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17e2844f81f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1de39c678c7)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be36c6589b)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3945686d)) (.fork (leaf 0x14e29451883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xcbd9031e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62744d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc4581300)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235462855)) (.fork (leaf 0x12622c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2744681d) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11a804)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d83b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e25c4781f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043f87d) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122814)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646a899)) (.fork (leaf 0x12223c46889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x19222424809)) (.fork (leaf 0x1722d459835) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f899) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb7d68236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133836))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x124818)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22e454889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x1822c456891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11d88a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2c45782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1de3ac678cb)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b634c6585b)) (.fork (leaf 0x16625449883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722dc59837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc678af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xee1cc33837) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239452865)) (.fork (leaf 0x17627c4d893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45d89d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4e891) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xc658523e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3746a855)) (.fork (leaf 0x18624c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xd55a3246)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043e879) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2744a893) (leaf 0x107607262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd1d9c244)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822f45689d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224446889) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc9d8c240)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x11e23445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822c4578a9) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd8daa248)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a899) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c457891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2744d895) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1be35c678c7)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xea1541a815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xcb58f240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62b45588b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1762744d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0x15e2444788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d459893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc3d802fe)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3646a855)) (.fork (leaf 0x20220438841) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744c895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xd2d9e33a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc32835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c848))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2c45782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c53867)) (.fork (leaf 0x1422744a81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea39452865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e27c4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429843) (leaf 0x15222414809)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e821) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc758730c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622bc568a9) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11b806)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a839) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xd65a5348)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422644a889) (leaf 0x134838))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ee35c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1622b454831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63b47586b)) (.fork (leaf 0x17e27c4d897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11d80a)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc5382f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1da3ac668cb)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12e25449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x16629c51883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239462865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e899) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11f88e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba35462855)) (.fork (leaf 0x14624c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb5563234)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xda19426845)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xd4da2246)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 1 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5583b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11e88c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f841) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x112a23)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb155b2b4)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xd159b244)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43b869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10115f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc52835) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x120890)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1922a444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622bc56831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a472869)) (.fork (leaf 0x17e2844f897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xb956b236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x20238440861)) (.fork (leaf 0x1722dc54839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15229c52889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd85a9248)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19626c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xbd5732e4)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a26c4681d) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc598a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16629451883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x121812)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc33837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1762744d88b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc59893) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xc4d82302)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0x14622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4561234)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x20230440841)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x123896)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6a054)) (.fork (leaf 0x16e2d459893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1f63ac658ab)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba354698c5)) (.fork (leaf 0x2022043f879) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de39c63867)) (.fork (leaf 0x1422744681d) (leaf 0x138840))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13a2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1941a825)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x122894)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x106a0b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2d459835) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xc8589310)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc56891) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb8569236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x124898)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2ec5983b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1e22c456891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbf57723a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2c45788f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1f63ac6d8cb)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625c49883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15422815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xce595242)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1121d1)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646b899)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844f89d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3544a855)) (.fork (leaf 0x18628c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb6565234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x102159) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141852))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xd5da4246)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2022043c861) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e29c4782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd1d9c336)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744d895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea15429845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xca58d240)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c69897)) (.fork (leaf 0x13623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c4578a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2844f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xba56d236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1722a453889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd95ab248)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29645494311913a0c42191c31906060c7e15b82b903e10c761758877062322840fb423f847e07c2186ca93085a020c0b842fb8be61732077c66f165219a2076c0ed01de07d217ccae10d850bde51c8a2907fd0bd63c1896d12750bc6419883703e50bbe549817915b605d2176c335113a225a175c873033621da174c2af055607c215ac24105010ace15a82b303e10a3e144828f03e90b9e7988f4084c309846b842e584c235ba171c2611ad90b861308d6a85bf09846b44225844a322a16dc22519110b661128c8685af089464242d5844a320a116c22d18f90b4e1168c7a85a308b463c42cf845a31da165c22d18e908c61188c60859308c462f42c78462317215fc23118b50af61188c588563002c62842a584b22ffa150c25917f90a7612c8bfa853709645fc4299818e2f72127c24f17990a5e1278bca84a309445df425b84a22ef2115cbaf04b608ac5d0429584b62e72042ca8d010901de544807680732a2401c4293945213a4361428594960a0e3ce895c85030c4c181427f8cde2c44336427d8bda19b213dc6730bb6190213ac5b90b762a92139c78112da1ed2026c04d03e1099e6c2879f1b0d09866b280011acd075e54981d70bee1b7a12fca73133d00a6134802904e1095e5488641161218fa119cbd517ae13aa118cc550412315a116cc710bf231ca114cc8d191e089e30c8a90844b31fc1078c8081b3310c6208ad31831033606c8c2c8017002c61e8c2d0446002c1178259187a03345f78bff1822002c12c80c7187a033461f8c25184e30646068bfd04be2fb2111cc0315a23012066cc2d17ca2b1c5f3400b84c2033412c8c01045e2fcc12b8be3049e2f4c1138225045208b4118822300163cfc79e8b628017002c5b8422384462dfa118c231171108b61168b96845308a45d34225844a2eda113c2331789033612c822f018e093c1288c15182e30145ff8bef17e22f9c5ef8bcd177e099c1158227173e2e845cd8b8f019a2e32133cbaf0b122eaa130c259045e031c6148c2b183209746088bff17e2097e5ee8bd515822f5a12ecc1918062b2c602425b84b62e2c1028b8c84b7089c5c7425997ea08345fb422f818e095c5f040c784b2096c117822b044e2ec45d98bab173e2e845cd8b8f018e2e3212dc251178109661278bce84af095c12882331785095e1278bd084a32ee40018bba849f2f1c1038bc8846708941178bb4844b08a41128ba4845308b41148b94845b08c41168b86846308c41198f3d1e762d82119c00b16dd08c61118b7c845f08941158ba2844b08a41128b92845308b41148b84845b08b41178f3b1e722d7a117c00b16d908b61118b7a845708941138b90844b08a41128b82845308a41158f391e6e2d72115c00b16d508a61118b78844f08945c0822704523cd47998b588453002c5b3422784462dd2112c225044e3cdc79a8b5a844f002c5b4422596ee088e5468b7280172a245b2400980122c1c005422180122c14005421f80122c0c005421380122c04005421180122bec005400780122b9c0054005800a2ad4003420f800a2acc003420d800a2ac40034003800a2abc003400180022ab4001420980022aac001420780022aa4001420580022a9c00141f7951e2a2c55041f5951a2a2454f41f395162a3c54e41f195122a3454d41ef950a002a0f6ca83001507ae53e800a83d329ec00541e794ba002a0f2c9ef0015078e4f6800a83bf27a400541d59232002a0e2c7b3000d06fe3d8800683771ebc00341b98f5a001a0cdc7ab000d06663d48006832f1e9c00341958f4a001a0c9c7a3000d063e3d0800683171dc400141898ede000a0c2c76d000505b63b4800a82d3183400341678c16001a0b1c609000d0586303800682ab181400341518c06001a0a6c601000d052e2ff8006829317f400341458bf6001a0a1c5cb000504f62e480028277171c00141398b8a000a09ac515000d04ce2898006823f1444003411d8a1a001a08dc50b000d04662848006821b141c00341098a0a001a083c503000d041626980028207134400140ff899e000a07ec4cd000503e6263800681ef131400340f58986001a079c4c1000d03c625f800681d712f400340e98976001a071c4b9000d038625b800681bf12d400340dd890e000a06dc4850005033e2408002819b11fc00140c788fa000a062c00708f60012061c00708f2001205bc00708ee0012057c00708ea0012055c00708e60012051c00708e2001204fc00308de000204ec00308da000204dc00308d6000204cc00308d2000204bc00308ce000204ac00308ca0002049c00908c2002a048c00908be002a047c00908ba002a046c00908b6002a045c00908b2002a03fc00908ae002a03ec00908aa002a03ac44f001101be226800880db112c004406988720022031c3e3001101861a1800880bf0cfc004405d83ea000202dc1ed000101660f3800880af078c004405582360012029c1190009013607c8000809303dc000404781ea0002022c09d0009010e04b80048083023c002403d811a0012016c061000100ae02f8000805301640024027805a0002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x126c71646d9817202d40f846d78e6213a42b746d58f3a0d0a03bc4eb00ed19ee65e867b197d0efe1da83bf13a6113a369c35703e11b46004845284fb19cc13e46cd81de156c33b81f68d9722d445c8aa48c97192c5d6429d853a30d2303c6071e091b263038f028d8f0a7461b423384662f62301c60317d11b16120824513b6267a360c78510f51af676f89d51dc11a366ec82911bb51a2e68586f31a191a2671588a31c59198e6a581cf1a91198668c8d1b1a16343467f8ae319ed19766ec88151bb5196636e8a928caf0c0456483088cab09c455b826c8ca726dc2e4464d860e2bc4180457793b614244cf453f913e226c552448b906a20e4198c33115310de6549817b02ed0ac6194830885432a4c27f83788533187431181f2839f073c3b08a9284bb13fc2ce425987f22a62118c5f70cc908be318863303e508b6102848a844b18b431381f2819b178c54840c7907e20ec0f9400b8c9a194c112822d049e31bc11882a10532002c063822f04b231446208c53180609740668c05188614fc5eb40cd97ba2fc40668c05188615dc5f340cd97fe2fb45fe8c13184a033461c42998532303415880d918410a8615880d90542309461d800b18a5194e1148c988c9b326c65542c98452325a127c2c90c9a0a7461d824f0542309a326cc4f053a30d46168c4d18862b54620429d849e308c610825d04a308ac604424f84560a64607422b853a1934329824f04a2192c115465384662f6a326c60317d5192e5d584b3175118f66ab80071ab118666c980051b2918366d082451b45182e73289111ccd18265488ed5138a3b5a303cf01082e3bfa302cf2104423c8a152cf2900123caa150c29918260a94301822f17dd0a66150860504660a62302c60317d905c60b88a928c072f942808be68c03374c6f38de91bb2376c6e68af51b850dfe54985f70ea20dfa2ffc1f7041a07d22fec4970c8517ee2f6866a8803105c4fa84008b87205c2e145cb94c626ec4d045c9934e2d344d045c789c61b0a2e2c31b09ca15ba2e1c81d03ed17064db89a48b7f0c642c045bd8a36124424545bb9086137c26a45b98af615ba2dac5f90a021b640b8459b8a7a166628c851b03e516563dc8593936a26922c3c9db06da161c3cc85828b0f1424401458386da07ca2c0c7cb0fa20c0a2bfc6690ab603e40fb457d927a2d0449f455b8cca0524334455985520a7c0fa417982f22a4a1fec3fd1531155e29a85518eaa16722a7ca99149628322a3c63d1521105e5138417153114f62d084d90a7716b40fb451581760cbc182451394462852288c0bb0609143e1d983b7154514363ce889681db0c6418d8570806b03b40fa803501ad142e09681cb034d14263e487cf03e5141e1b4836703e114163c288db107a140e511887289df21dc5a0887889b31684084859c871f225c1c7888c89a705f40bb44d182e205d402a84cf82fe07d2266c5c10b862a92265c96f12d625a44b681f70b7a16fc55244c79d6a25c475b44c5916e22ec0fb44c3936a1efc4d044c182b22afc0ae44bf95260fd40b844bd89be15aa25dc68f0d1a2a9225cc6f90dea2a9225bc66d161a19aa25ac5b10721126e45988ad03ed12666618cd4892b342c0c18d0c891f18441b6445d8b5e16c422e448994962134243c79b090b225c58c889081fb03f409d81f289070d4c1c244818f3a27841c6447f912e2c6c44a43f395261d6c27c86ad07e50eb64af8b4512c504f609e83ac88fb186c23dc5d70b99046e2f9895c820f041c08d85a288f33ba41098eea88ef1cd43a281a8871f04641c744758392069a220c79d149611021cdc735073511ce482834488e3284459e8a1488df0c1457b830088db37f4709446b9ce6084473a44639e16118a234c3111121119e57c83fe88cb1b9c54944578e6a147453a8621080e1ca222ac5430aa2115c22a441988323c52231c4191e2511864b589691549117e28f856c86ef18442f9837688bb291451d8aa488b71d543b281a688b3168c22bcb0d0b4911562a185510b451146548863d02a218ea227c62114ea269a206c40d1521113648a84b107b10fce1f98a928897146426a44438bba07da220c3a9111910fe20a83fc887b1e4444a443b8d36173221cc41507f90fc652a83f0886f184c3a3842f8cea19b2210c63d083f19d433c8aa4883722bc55244199e1e087c788440d828a052431c44078d621abc0f943f3949a0fc62fb86dc8753213c1d443ef94d22a1a1f1c6790ce60e441bd81f687b3167458e859e87af1ab435581f2879f1cd428e856a811318844d3401980320222082c10503e50f1e30b89aa875b04e431d43a9909a07ca1cdc74503510e663328b2d0ccd0e5e2b58b1d0ad10e5609981f687272a4431d8b2d0c710e4651e8a4715490e161c28a98871f07140fb438d900a2d24401438b8f0a288c49c438588260ffa1c0c8550d5a149426a437f95261aa452686dc848f087c221423b95221cd43108a91093a26f431d4235847608d40f8423f848e08fa1bec3cd079e19921bdc88d032a224a1bcca93149e1b721bbc2090d4217542e643738d0e1a341884371836a06aa1b6c5f30cc90d2610485d50c3a17321a3c79b11190d1644a8b4711250d0e525883511190bee30882fa8683201c5a2880a867f04b40d3433b8fa22744401433794962a6219ac35d066310b41fc43258862) (ReplayFast.packedGroup 6 0x15b607b80f30ad920ae2d584e30add171618c85ab0b8902c605680b103e120a60b98ad902e9209e3098728904b288c20b83fc8927124c11646298c5218940f9482389961f0424b8732902f07240d7457f9006201c0c9857e902b187c30d81f2826704cc09a87208227044c384480b8c3611ea400c4e50b5615ba3f1c53511be13942d587350add1f762ef81f68fb324fc0dc89388faf188439447d1836a02cc0d747c381f607c23e0c96d12de07da276c4ed09a91ef631089b713551dae12080b10ed51b4e1aa86d28f7707fc0fc443f887e2a621b2c1110e110d8e1b2836303e11dc61ad876d8822100a329c6210ca51dae019812b005d0956296829c84a7094c12a81f08ed31e5c38c4767831225723b2ce931d550b867428e5b05c11d867188e448e9b381c70d46639bbe37d231ec2671b9118666d98dc88c1b36cc6e746098c7a1832302cd111a4917fe6888d2a89bb0b5467d447d99ca33ea225cce51a010b2e1658cd4888f328465b42df994232c2167c2970cc6378214bc2670c32372a133c267052e0b3c16f8d7a84cf099c6da4297888e0a5c3b58d3c888f11143b48d26888b0f8c3b38d1287c70b543b28cfc85ab0b543b08ce6867319d433b83e285ab0b2c3a68cd6859708a416a8cc4845308a41658cb284530af41148ca28553244419c429f8552206c410829f0bfd10ee31282090be6176421d43e1909e137410386a309f6112a0f0c2090d5e11f201fc1e1007d0b2622383e080f3111403c422b84560b2212dc22b1862096c3048c48857b08ac15e86051865181e3b6860688f311e43b847b78eda1dc23daceb31d891ece7598ec28f633ac476147af9d1a3a823d6ce8d1d3d1eae72882e48f53389c71f47a79c5238f23d2ce271c791e8e6fe8e148f4337fc709478b9baa37aa3c4cdd71bd51e066eb8dec8eff0b646df42619a6209823bdcd3304c11dde6848d1c85b7342468f42d399ba33c2005c00b199d0b2661882bc84570b241158c0a8593301c60f42a59e2e0a9214acf171e3902a60548cb8801702a40058cba849f0a5465240a98eee0b2416d82d30152093c6364777852a32a23b9c295194d0a9678d82a488333c3420c46079dfa181a3b8cefb0c0d1b2677c86c88edf3bdc36444799da611e23b6ced108f1192e767864a8c173b3432546039d92180a172ce6305c90b8e73082e288d7397c235860b1cd911ae2358e7a8cc7371c30cc2671b610b666c082d885af35fc16b42d19afa0b42306cd79059d099e16f860d0c3235dc1338d888c3318646cb460d8c1a3692130cd4504c10afe6a082be853734fc14d463d9a760a5a16fc76b05be18f469c86631a9918f631e8d5a8ed7348c3b4cd0f0ecf33e43b2cce30ec3334c3a6ccc105ab32bc165c229193d0af6623825a8453182411482d50596319c62282bc845308a46484609985e18166038c1a84672e6c11942e7973208ca152c2e7054a181479342a5854a3cba173c2e70c1218147924609854a3cb223cc4791dce182476e447988f23bc2325c64b1dca182476d464b88f23bba301c6031dc6182476c460388f23bb2172c2e50c1639c2172c46b1cfd0b8e171860b1cdd0b8e2358e7c85c30b843058e6a85c311ac73c42d985b20b841338d9085c318646cf42d98c1a36b216bc2d705b2099c6c742d98c32367216bc60d1b550b4616882d704ce363216bc6191b350b463068da8859f0b3c16882671b150b4630c8d98859f18346d3426184c20b3c3318d54859f18f46b142bf85ca0afc3318d52857f18f46b0429b85c60a6c3318d50853718f46af429785c20a5c3318d4e852f18f46ae4295852a0b640548c6b05a10a561148c9484b7096c16b82cf057e31a212dc229192508ce14d860304660a5c12d82950c9516f62ec86a10b99136e14c850903e612b42de443188621432268c4d115250196103808300c903ee1048123022203ea26ac20709b613522fdc6730bf508861108a6314fd1906103806700c917f618c85c48bc72a4433b85fc8143081c050808300c916ee54889b70bc61902289c2070a3216ea269c2050b7911ee104847a899b144c54c410b9526042c26944cb92d225ac26684ca8e8f0824090811301f50fbe00483ee897b148c25e4739840e112a1c0c20707011cde4d889c7134909ee13d8a9083af072c0eb4273800a09ca17dc20905f50cd619a8a9888a70f44004832d08a51cce2b68b130ae51c160d48add0355145e273820d0e0a22e428b43ff87fe2a6209ec13d15211cae1ff8a9887f30fe454c46e58dca2a4a370c6e115251b8e3718a928dbf1b7c5494721800e1daa321c64315211c6600087728427084c4f84711800a1ed2224c22108911c361068516810b140404241f9800207e2264c00309911c2610480fa8c1f083c30746f9840e0192017c205005d0f9610983e48b9b08242e6417382e62a4a0bac175152505de0bb8a928c7f18fc54846398c722a4237bc641152118ee31d8a908deb088453f46f394222a62378ca1315311bae0048a868dcf283454c46c7942a2a621fdca0f15310b1e1fd8a98853b081c26a42518012114a111c9c3082e24e2054c2c70152312c62085b3188502a6363829d185a088c14e8c2d0d8e02a41288c1f180e0a6c3018233052e096c325829517322ae45cd42239832307411182508153300c0548c048dbb072c0d7449b9c56))) (q (ReplayFast.packedGroup 6 0x1040ad4b3193a21ef2596c4c71d752ade71a846b956e39242354b2988c215f2414c02100362a4c2678081105101164148a928087010c022815a964b008400d8a9303961342590c56f161215c24e2c67713892c5e35386a503e52c560b381f6962328c437a42a79bb20a9c6ed4af58efa1c62151cddb054637623b0cdd915ea376a170c76105c1241e48386e391be235a19dc79d06751b863718b270dc12c1e31389d3134d0a0e4e88282960b17844db893896072a4424e87450c752c065498cf50d162bee67f8d14917b2ad445e43ef8ec60fba267c17d099d2be6156841508052bce2ee893895e302cc382466d8ce617ac3364aef953210b41ff49379526286449b839487e30fc45494aed944a2a02330cd1b0cc233d467f4ae98f82258a573ca4b09992b9625786158c2a2b86248822c95bb18542694505956a3a6a06ac0730a09034e06a80d302ad2b6627281f68227048c0894ad78d522b565278a16822304440b8495f92ca2ca44af4ad3944624ea568c73515212b2e39884e90ad52b2634f8a29142d24ee49d8b2312812b1e3548a4d142d052e0a5866a958b1e6c38c4ac1952605dc56281728a1b2784142418b92021432082ca4b142d037606e818b02092afe6e18de31bca19746d78618935f1d3c4d743b18762212229dc5ab0a752af62d08b170b492aee25885a094832a442f089b70c7522ee18f87ab882627523b9ca1110e91af635e88ba8c0f1af4303460994821eaa170ce8114820b82301c6bd0c0511ae520846a85cf0b9c3b9426792061822119c2e7120608cc1338dce85a3240c168444585ce08cc2228d2a85af240c16b477f92061dfa127c2e7049d02a617380a8852f0b9c4818233052d18f611982e7120618f226ec2e7046613721f1c2e704660f8a167c23305ce240c1678df4957308cc17384451a490b2e173823305950af6173823305790366173823301b10b56173823305aa3402169c00b05a51ede35e87b688f31af423c464b8d7a192a305c6bd0c151ebe74087ae8f5b3a043d642e394820b8a172ca411ca60b9255bce811d112ad67408e8a84a3148c29381f283bb10cc1e4833303ba0942559c1150e112ac63988a9c955f048409281f0955b045c0bb44938a3618b42494aab825a04bc0f84aa9892a3462553c9ad13662a92550c0af094a14f2546ca910bc6125c33b8a8c953f07dc3e0879312c12a763aa862b0e512a6e43a8b3f10ed2a5e420884303e52a5651186f2951f2a443218a8d9646151a14fcdd9053e376a545c4b113c2200a11ec23d048607c2544c4f711211c160da8704950f310c2d98c40950b300c2908c04950703342f0815e95031f0449f4a7f83e61df44a14a7d824e07240d64a7b8f0607da537c1cb014a06aa114c23305ce08a433d849885170a2c1468aa294db240446b4a6b894212341164a618dbe2cd432c4a5f816606d43824a5d8f72269252dc9b5135129263be893894772444480846e80170b9c64d8a3b00150b9e63180cd18c908ce5488233093e0b9a520ce5711e6395251dc24f015128e61e583ae946702cc47349e593ca258a299c52f0a6607ca516c1bb0326223a45bca6f116d289e0f985f50691287607180f50b3d28662d180e10b3921be0cb886e942b2a6452786f2942716bc2d88aa494232c4c43d4a0f8376066443a4a0d83ee129c29e4a0b93b612c4112857e93f716ac27985a293f30f341d744f989f21ce2498ca49126127ce3ce896693e3049c4f7c1d1034d080e101821a93db276c25888028437086c0fc49eb894e279a4f4c0f701e615a24f3c4ff07b1199e33985ed0ccd27960cb895c93c719cc2f5827e93bb292c4c149d789fe1ba24eac42d080523fe0e488fe9393291c49849c58ce607da4dcc88d11ee225c08c81f6935f19d4334441d89fe223212dc7750e3108ae1de841d0891036611580d904b5176e6db8dcc8527176c39f8292932b236c2a3498581ea151a493c9271525260e1888485068a1e5427a81f6930313ec0f9497f8bda258c0b3866c92f7228427a889292f33a5c75449738f2a07da46cc8d90c7d246611885f71231255e6708ce892ab2a4c2f5866d02c611924a4ca930bd61b940b1866c928f104c20149459a161bfc68644c59c56131471649378dc6052c32c493193ae0fba497c785136a218a493c4f7112604d4371491d912e046444645cf8b9e173248dc5f713a608c448cc0e30cd9245e2e681f287b7074c1ed8250922b07dc18887911131244e7118e38920735cc3c38d7491ff049c0d3421d843a07e247cc0eb01be167a47bc791112e06ec40648f591d60c4444948ed8396069a475cb1b09ee21b2473c3150605239631d80f10ded236e4d889bb154923665908546917f274c11848bd9d363ab475f48bb8f6e182c20c876f052a118c15248b793b21baa459c6ef03ed22c60e98aa2915b0c1c57983029157184430a81f2915333a467f4807900e2d0c452c4a913b62022403c4a913b6201a43fc4e1053921be0e28894890312c4240439589fe224c1bd83950b4521ae486886a90db0c440fb8791112d21ae27f84b10b39218e49c8161128121860b4814d0dc921562d38b190b41214e2d584f50b45213e20a82c690930f0c1d7484589d21cfc2b5483f8c2e2a4241dc4a50cd203d42d0482f83ee0c442738878905b2a4c2fb84ff14aa1962413c735104d) (q (ReplayFast.packedGroup 6 0x7d2554ca9319ee340c5544c3b9532104415682c6987302cc18c830295fb2a6457e83f898033aec70f8ea91c6a300261bc27704e130d62828eac8f8f1f1c3e681f29867030c05787c09863309c1344c2f92da2502615c60504cd30a60a181f2984f127c54845298a521f345724c2592da24ea0c9c193037e257a0c3cd0b030e34320cac195038a257a611c79512be07142424c218242049418f4909865e029c18248b7921222da60fc2bb0601307608080fa9837133c0bc42bd950a0af258acceb19fe2c5260bcadd1ba130563918d2098271efc3e281f2982313ac0ab4afd95fa0ff2607c69b0d3a07ca5a9c87116a621d215eca870579220e093881691030c44440888314312d3e4d38b4f134930364e989a49817073c38b81a68e8f1d1438787768c630d8c3a345cd8c621732604c961168e258a0ebc1cb152613dc45081d7023b04742774c07824604ac18f482d95261d6c4164c0595320d745774b97861e2e5a2accdd90ab2376a601c29b1a2a34a2024c04902e130062358e9697ff17dc4b3490789d2241a14dc9030535099e4818266857f240c15f477b92061dea130c90304c10a5e48182968c7b240c31e42cf92060b3a483ca2910e5235628f89068f6b177c29d46d38da60ed41d740c191aa030418146bd9d460b6475687b50d7a131c75f4bfd855a0c4c2c04bfb8392069a025c0b9009600ba2f2c325050505462f285cd02a219c25a5ca9913b6243419883f9064a1e745da84fb0a1217cc4ae4ad5908e2b5245ec4ff121a1b523d0ca99145220d437946019b6e374c30087811bf61e8470787a51c462cd471c87b105c622f435e47298a3a1cc43944957813e026c2588baa8cc33464330868b12ad25562548b4a92932a4c4aa8b1b12912fe65498751162e07cc2f8846497ef1e4444e847e8ab712c43aa855a97eb37644108dda962b125468a454391ca2c5437b45418a861504547486b8eb621aa224c40f08912fce3e684af10052fc6254882110092fbe3ad85f70dd12fb6511810497d7073c0e58aa110a621b25f4c97b10d92f9e455866a97cb12a433b866897c719b447a4be1892207ca5efc9c50bc2095a5eec311173613dc1a24bdb82ba05643a284eb0ad52f6653b840702092f5e3a281cf03592b6656c831c973b22745ce4bd595d21f042f6897312c92f4e3e0879512c9245e04b809b0c22175c2f88916964b02045924bd1830205ec5514017802e004418f4bcf825211d25e6c0fd0ad52f2e5e38a16979317e40bb44d58c2e2a420bec4f109a9043e549817d021e2b025e3c6a10d4607ca5e2c1cf0ea20dc25e1c9b715212f0653d8b091001240e69b87451a6902a648180a915be32d2054c0a919952b7e65e8cbf15be32b2473c2ad11cd2efe4b787c109ca0c7202cc15700b2056249bca93149e13fc49b4bbd839e06ba5ddc4ff1431085e10b81f897732a443978a40939b273440f88048907120c54c4bb789be0a725dac88d16a2223a5d9c91112020c225d8c8d1048a0c0a597c9a9165e267a5d7c1cf096219a25d6c31b10ed2e4e11b8b929757089433247d794ea1d4c28e87d69753276c1e3441b914e106a5d3c9d3138a185c3384ba5952219cc2ee86f6974724144888304974317dc4e9895c973f01cc0ab4b9d8f061dca5cdc31103ee1e5444b44d38132134a5ccc50915c92e5e18b8aa2972b06d405981a897270c4c1844a7b89ca16ac2b8436194461f045408ad30bba29ea1afc35f06c22ac25c8c90d13cd2b0e0ae8ac302bd2e3e05d89f089a70a642694ae3892215ca566c9d3078d1dde0d48acd03590b6e3bb82db1a1634346818cf715c633d25c6c50707f12e2e5128938971306d40d74b75882e288c5774ab593c2123a3d7c1010e8d1eb607b80e90b49182630487ae85cb0b943d742d185ca1eb214dc29b05a1240e0548ccc8f5f2ad43d742d9956a3a7216bc2d712060b646e04b6585ae36f256ec2d71b752ac605e8b64886b296421a8a928e8b1d145484a7f944629fa4ecc51d156109260da80b3024e205a101c2490556080a1f7c9d907dd2a860558aa0944f14743a485af0b412846426876884ab1a7427082548497092c5ba44938f8a124a507c09f144d27262558adc82270d840894321921627220ddc19903762844507422b864208aa30dc69b0baa186c2e64b87882e27dc1fe444785ce111a1c0c4df09fa0e025a4cb49152529865308a92970b17e42fb817903962a4a5c1c7d50fa607ca5c0ca4b0d8d0ef61de83bb15452dfe411857c96fb2a6428382c696f702fc1814b798bae2a425bbc7510d52209a54aca99106a292c54a4b7586be086a171ce4d05c52dce258866496e302fc1b14b6f906e13ec1a24b6d809e00ba5b5c1b703622a8a5b4c1f3044a17c434a85d8942b2a6441a8a290d3228525b3c835149e224a5b2c0bf03e12d8e24e849f04d12d86196830896bf20d454c40d78166035a5aeca91092229022ecc5d90b99124e255849296b727940fb4b5990661e6c57a4a0b941627b25aac9d105092d3626f873894171e5c5054b4b8cee19aa5a4c1cb05dd1bd651a86f48cdf03d4070866e968b1e5448d81f68b9f17942e74b3f836a056a59eca2703e51dc61ac835b03e11db63b6877106b207c259dc32f0615289e04d80970d2a289a59cc49f0c752cd630487ac854f36bc6db42a385460a9c5514041807a) (ReplayFast.packedGroup 6 0xcf60b2815a8553244465140c9812a2e62036c3110689018647788f3005209c41348a9116c60fe463d806d004900fe3ca8484804b23cc6558acf061203240128061055200e401f833c81ef2a4424b84550aea263407b8c5491f7070c0d881ac88ef14ec399405988ee01642fb80f087132284544405988ee0e8c200884f15322a441ce83a5074e0f041e4886b0c2e26dc5d28a8d00b20aec419848b106e0fe41638069082e104c207838910b623ec2f88af487132b3c479831110e21e143c18a8503ee0c6427b85fd0ad6047c2488bf903621dda02cca910c2e0e741d18a8d136e2e94188847710d60f241e08401109e2a641d283a700b223cc4778b6304e218ec2eb8c7d10d60e941d3841708121dcc3be83890db22b9263ec72b064a243447a4af5827611ea47dc83717320bc236cc6a719510e263bb851100c22daa02cca910c2e2a644db8ba5151a0c4427784eb09d213940fb8bf7173a244447d890b082e28ac518872b058e108c1c482b715ea1c2402c86d895eb107c2dd46d98db22e5c182447787462a6454984770576122c1fc8833152220dc54c85e50be62b9223bc47715262a4430b83a3109e0e741d283a7180a105c4db8ba5151a2e7418881f715b21dcc479877d16c60e4c06685d718fa243410281f309e20d12572c50915c911de1d1884f13a611dc1d1884f073a0e9454888f316c6185c4e989b7174a2a34547863b0cea19e42eb8ccb0f3a2bd418888f111d232e4278890b1989332e2848b5915c911de23b84e5199511de1d1884f13a611da665ca910c2e26dc5d28a8d03ee1e5457a4ae595ca07ca662c891198728fc55244779522185c4db8a8d08ed32e61888af509e20d1257aca9903ee1f045ce8cc112c926164ce8af5053111de27781490621115622a8a9082932a444b785dd1812052412b4455892e26142ba440188ee2a4465c8831074e1cd43a281ad039e274c64c86170cda1ddc1cd83a311be2a6448284ff08b22a841ca884f05fe115429d832508020baa321cb630c8532e623b8a910c2e26dc5d28cb31971032e2ba819116c606d406581a8997320c452a890517b932de05d88ec99672a4433b84970a8d11de5488a9319720e9c65b874508ee06b43bb81cf196532de5488a9315320e8c4188617136e2e9454688df196e10b43958417082a202265bca9107461f2c30b8a8d136e2e944e989ab062220c446f8a99109e32dc46584ef082e1394661872a99670e8c41888df13a6241417f8aa1066a32ca661c325173533061928cbb882e1caa65cca791522274c3de87ca996f213c6474cb3909e0bfc1638417191d03ae075856e99630cac1878304995f116c2588b90995723cc46f8302995313f45db4ca7862213942774ca5906223d2651c8f311be0c12650c1c1035d1da63be8768993f13ec5da4c9994fa325e61f8a928e7313ec41b8738992b26d43dc89aa97db20d45f64c93921e1baa628c83118a132460578a0c82f705ec0bc44f989be13e2617c783185d1c663be87990e31323e62d8809973a2b62342c9d318262e0c63d88f306263212340c1971011058e340868503ed052e0b1814a991b32040a1895694231df45084c8b949610b43634c898eaa3202643c755189d2c3e29080b30e1e06422d3c0c3016e14ec2d38b0f13f532165ce8c5b15b2320e29d8aa1094a2c6658c85a68947128c0f943ad8f8225941d687930bde07da5a5cc3f0f3a2a4c5a589ec99032434258859d01fe136628484d898632e5c6184c7f8a7615ba078ca5505050386070857101be03c433440e181c203d43344c7d95320cd4559831e98b317bc1d6484f95320ab442748d594e61f2c46a41918e66309c0c844d98962243426c8a0a8323064462c856e97570f2c05d83cd096214844e98ab1000224341ec885309f62eac50589990a12050c1fd4c7b986e0c2263cc2090be631e4558463d8c7a198a634cc6903e520264048b0f101931e64ae879f03f131de40d81f698eb1e7463a4c3f8f3a30fa63aca55174130fe4868c3d89fe29545da48a581ee22923b7c76f08c52a165428b9704e12a160318a848817018c2054a85972e2a8c030830888172e5c551806106091016202840b1545240e07f85088c0330f461f86008d7b30fc35e422999a22a141144663987a198a119ccd1150a240c1194445950a334422247a3987a1e8a236cc3d08d918f65428cd10c7913765428cd109b90f8e5428cd107c52ae65428cd115710b2e5428cd10595036654280d88933334424c42d599a22a1416a42d399a20b4a005ccd1001633746794419987e1062231cc3f08c531ce61e8df898e3334466d4c6f99a23362636cc3d1bf531ae4868a0a98a31f2c6284c698bea2572633c90d095a200a4f4c9e9062207dc0cc887898cb2954631c79d12c9318652b8bb4959f0c0c567830898bf0cbc62ec0bb0601316e2f6896f181122ce37688b298b323cc1344c5794aa2e8262ac0e1101127b648689ec98a71b641804c5191be29e42958a6c989f1474486885314190b3e18f82c6852f334461e8a85052e198c62082ce989b125467a4c4b8c7e1f644e2413b827624e2624cd1719c211f24d0c9b70c422682623c4b113b619a22ffc5ff053531161b18402988726d44d04c419b861d8261fcf0714ae3c2261ecdef107237c2585ca9914ea1bc20c8c56f161615ca0c6c191031a)))) (q (q (ReplayFast.packedGroup 6 0x1464505406189ea167a02cc3cd1522185c1e584b106fa17e454983c907820e741d289d3106a243419c859f086a140427a888b02e6282c1c68181131a1424618813c8077288c5468808807300e401285210a3a23fc45e8a9280730e9c01289d31522185c29085190a3a146c0d381cf106a292c61184d912f622842c68489091e07ca012c039004a01843a28a9100720f3430b89d3079612c44d780f711e201641d38777019206b2012c3a5073a2a4403088f316c60e9c46f80f7172a1ccc1e683cb09620f24477802904e209a44e98025121a051429d881b0f22201201cc0f704221d1401c8a7d187e2a4a01cc06111de03dc54882110ace1d141ce83a511e609c4031802904d22d8c1d389d3035a06a403a80bf007200ec16483df04f1084602c883504220e941ce8a9100b2274c19e421180c2237c477839d074a23cc1388a9116c6016463d827710a2328c059873314961004611853a81ef2a4439a805914ea0844421884101ee2a72108c21100b229d454883cd16ee0f241e5873500c223bc1ce83a511e609c403188df005209a45b188f111d200940a2845515260f341e48a910c420e941d389d30176144465886dd122206dc5b58bd1043e109c5a48ac10a0217e44aa8437062212d4523889288ab2a743578c8884232a4402c806111de0e741d288f304e2237c014826916c608441e983d508aa214401244559522016439a821107aa0e941ce89d3067b292c142879d067a05344b2421195221cd402c8a7516ee2a4c22a8a910e6a188402c8a7500c2237c477839d074a23cc1388b6311e22c4c4e98c7b04ee21446518a9d0eaa2c3c13e853b042226342a3867908ba308a22ac575153a1d5435784548aeb018446f88ef073a0e94479827115222d8c02c83a713a614440e5883512221f442008a4b0f3a1b545f8886d02121cca2b6c08103e9136e2fc8178896b2a4420f89948927073c4e281f7094e19a222bc1010e110b160e580bb034d0b0e59c826c84b7101c54e4221892e16b439942118eaa272422b81598f1e096a07bc6af01ed038607081f282a31aa43eb40f7880e038610284da8197129c2b6880480c3016441a8a9107460e741d283a713a601843a2873516121cf43a180e1035a1ddc0e78617019228e45258c2309b22e5453d40c98c2e073c41a8455191a21ac62384b1121a054454986790b4212d45f5406193a60e74064805900c20e941d38a910c2e20d45468a23191e0ab406540c981ee01841e083c9028a01645488617106a0e741d283a7136e2a345118809055a2bdc16182c516c6290431d8547019a175c33a867902ae05640648493144626dc1108a4f07222a4c108818116d5124e37986c714ea26645ca8769179905165488617073a0e941d389d3152219cc2ad84b1175e069c33582f3028a190a200ca910c2e26dc5d240f79522016441a83a3073a0e941d389d313f20f5452582850bda0cf2034cb6b035d01860308a9101ee185c0348059106a0e9c4e987450e6a1d0c0d681a90eee073c2008a910c2e016441a83cb08aa24341908c47096208245d585a10cf2286c50944019496308c26c8853121901864e9806100b20e741d383a500d2032e5258a910c2e20d420084cd09ca29d42d580ca80c303dc02c839d074a0f2c0304339921a2fa2030c83500c22a4430b89b7174a2a34511822110120c4c5b18acf17662a3c1c985d708aa28cc39988010b6215ec19c40f780b220d454883a3073a0e941d389d313f20f540708a4b050a1e744b2814d067901a654880690c2e016441a83a5074e274c07b87450e6a06b43bb81cf09260e9c3a28a910e6a1ddc0d681cf16120e6c30b88350746274c1e58c8d08aa243462382090b9e02fc49b88530c6a18dc5f588bb13ea312c54844939496308c26c88530aea2f0207bca9100b220d41d1839d074a274c32a83a707460e941ce8a3909260cbc1d280f718b9195632a8a910c2e20d44db8ba5151a288c4048af9085a0c94549890d11e919561428a4b0bda0cf22bac911120a195a26cc27d03ee1294366449380b20e9c1d183a5073a28e45488617106a274c2498a9114ea2a7435786b113fa1d544e986850f79124e5ca88010803292c5468bd481ef016452588351522185c4e98a73120a235c4bd898d19662f52034ca9101c201641ce83a3074a0e9c4fc8a4b07aa0a0c4e9879d12ca053441a8a9101ee139403440f79522016441a839d07460e941d389f914960f5407b879d130a243464f40f78506274c3ce8965029a03dc1888484867b24344bd806881c31d1439a8c9880d31e744868b9b092e16b42538733100a0e34410865480c329cc3e58a6c80b32a4402c873508020e9c3a28a990eee01a447783a511e60e7413881ad039e0e8c1cd80bf1932018418f820908aa09e2034c3a715322a4402c873f0e6a2e543a28777161229ec0d681cf0746213c1cd80bf073a0e944e98c990c2e01a415d831f0412115451c84930c2e073c07084eb067a105c642433d867a1caa070c27d15322c84070853b06220c743ca8cc10909124e13e8a9314aa13fc48d8b4508d101a654883a700b21cd43a2877709b22a64548805907461cd4163840f082e0fe41928069074e0e941ce84010e8a1ddc0d68075039e213c1cd89d303820cd45a58849190a31e4542849305e11366549886a88ab136464084df0e71) (q (ReplayFast.packedGroup 6 0x1e544ae4ad589be21ca53bca7714462b5233fc905123d19f633e867f15492c3e58784ee96232d0c1c44b0f882e304257fc84f15fe10e2581caff058d2c0611b8b3a95ef036416f4af59bce2a9a2f3c2ad06262b3a198c31f066110e6156843880e71054039815a83af108c0eb45d38d4a174c2f385cc95cb12c43ad8b908bd329543ce895c88973384674844b0bd12b267128e38957f294c6494abd869a104c5774ab999c20f8c6158c4d145d245e4508894861b2a4c0ec830c8db302dc0518ad88a47148c36c47af9d6a25c475b4163997a058c65f477f83ee0c443864631802618c20a8c73502a10c9e34d83268ef7027c355891686a30d443d742d78ef60b5a130c26105ad10663bd877e852b106414a47a398da1e8a559cc6d1c212a9e6368e0e815302a463842bf9a5e0afa544ccc918dd096e53a825a91ab211c5ec46638cc62a62428c851153122de5c68a9890d721ac54c483d907a23521bec37d15211da641987688423084454c45e5885a1792269c09509a51de60e48bae869f1d8c45b4203869e080a26ec6a50bea202a1efc77907bd099e26e8266950b2a4c35384fd0ea20fc253dc06702ad028603380a0826f1d4452a813694db0ab418a88ac8273302409c857c842b104c16341f9842a07e2032c06b00c903c62fa80f090ff13f443f4a5b91e22c4252ccc0912ca295c2da46bd9dea1af2517cab904cd28860ba81790bf2179250dc23706322422505c73b0e5a11824fcc53f068927d668a85fe8ef31de458a46bd9c4a38e417182e50d7a11ae2358e3513e3385c70f49ef91d22a9a3ebc3110f821f5c0fb48a5880e2fb2403c8a5100e03cc2b949a9886220924cac0af1905261600284ce92eb0ab4140444591d22a9214dc4450535255e3e08964926f2444184492188261dc416340598f3a016248fc4ff14aa27ec2d18a190f8230244b285ef0f2a14ea09bc97f026d23b627a870c919313ec5a648c592d2118429f88e909dd16f62f985bc8a7b14ec58c853c917b08745da46058932112a28ac2370a2901d605b807489bb137424a860491772444326488b855a2e4a332c4ab0cc921ae5318a210d8d21465e387a08fa314243e848418f961f421d2c91f074920863e98b58903728fc55347dd89f611623ebc7950f061c423e8c79d13d91ef61228b8306111e4e5498a5509fe1d6c2fb8a608f1f379463947798e7234523bacab303e115c629d85990ae1173e3ad85ce8ec32edc0f947398d1633da32ac65504cd06fe3c981bf12c91b364b6879312c91b263ee857c8d2b29e4342c7cb133d1a0616c8eac8cc71dc461d465588ba1812321cdd91bb62fd463b4637894e2af231ac975142503ae075856a8c3707243a281ac8c0731cc3b08abe8bd30f7c24a8d148ba3105c1ff45cf8be2255a0dfc1bf0d010de654981c706f1169e69682be8b1f0d8c12c4583998e31ba2bdc4df09dd15d66f18c7284eb09d43e0449385be1262247c9a5166626a21cec7b90739118e24c8cea88bb126423e445589e6169a21bc6030d92118a21acdb91b99109e11285828843378c6398e0a88171f044b043df99d633d45808cff18910f265118a16878334a414d426f846e2e5c145826e874f25fc5ad43a5924221ea1d1c0bb13dd0e761ce89d11666296a1cec9d10b290e363a889e286fb19cc2ee863e864f17442f485cc806700cc01741bd837a0c9c224433d814a06d436e42c98be6186a161ca35145e2a9213cc31116dd09de0f9825589f60952036c5890b1a01b210fca7514962b22108c42503af102439541738c32198a0a2c779158904de52a8b45174103de34a869703e501d6051831109ea11ca031c78312850186182846f175901662848c6680af1dd43b94039834e015c0d44025804a14740128521074e00e454c81a9034e01d41d183a500c223b45498059057620c460f82c70656102463a83c116d501661d380250a42069c0e78a9100c227c430b89d300722a644768a930cda06a40db81b100ea0e6c1d1839d074a018c1e089b7151a016420b872b064a108c47a8b6b120232c202cca8d1532016446f8901101223d420a8a590e55016654683110a42213c3b988090f0a23cc4788ca304e2244420588f5043e294c02c4063874e009429081a7039e2a4403089f10c2e274c4768a930cda0e9452a891917ba24446518063119223144db89aa80c711bc0e78a551742075c5a24061804a14841d38039153206a40d3807515220e6c1d1839d074a147c28d806105760bc460f82c70606187402f840916d626dc2eb806316060b0a030c02500722a641d38521034e2a441d18061082e1cac1928173180a32bc5494061874600e4012884f163a0e9c29081a7039e2a441cd89d301ee0f2c1e680c908022e7448684b1133a018424940f7874600e4012884f0a3614641d38521034e2a441cd839d074a185c0e789d3026e051465180f7122212c42c34173839e274c0b9861718461364450897b090a16343cd848f0b3105ce0e48c96828b2a3464740f791e623bc61b8ca280b32a444748545084100ee2c5858f068500e6012851d074e009429081a700720f341d281a90e8a016441a8a910c2e073c4f18a4f151a23d44888a3b194600ea02cc0250a420e9c0d481b10e8a069c0e78a9100720f3430b89d31526072c5d786770ce6146458e8058819312c458e890d00c2) (ReplayFast.packedGroup 6 0x44c2eb87350a3a08840f6857d10b22f043e0403f862200fc0fb41138e6a147411082f109221ccc2d587c1022624ec42d8857079d044e42e8859079d02c6003836906ce02c412683eb0645001e12683d5000e0ed409383ae800f05ec003899914ce2644538824d136e1cd428e82210c420b04427828b056e301c15c811307aa093460383af07660edc4278211136e1cd428e82210c4208140f2819702922d6418881db1219044e18f87c30412044c06685bb0c76059c248831116b207cc27d84df09de15544b688c502da1dfa145c84f04b22c5419a8325173a05240fb828b13050b065498c3e84df1df458241db868a2dbc27a81f30f8204e20cbc7350a3a08840228b75085a076c08b8a77173a0de43c28197093e09ba145c5c50447244418441e5849a301c29184ff0ea626dc28e87350c42243410281e50bba175c18881f311261df41928cbb14ed079631d857d093e1f8c02589fa832f147439a845108ed05ee1248c3f1525044e2be80cd02261c242fc8c08824713fc5494007800e0aec16040ad8f8224fc6178442800f26dc15d8621058e105c11182bb049a02b418c865706522a4c1638259085a103c20b842b04220c9441b8833008a065c0038501111207940bd85f913222572003c24d06320c0c29b8657065224441f58a1b07aa26dc3108045117a082409180fb03e60ebc066899914ce29c4287893f14d6001c3e084ab08c216dc2d242238e6a147407a81ed985e07b42ee896f127d07b628e847703ee12445e082f110ae12320f2c28b0a1e09c20cbc24d06320c0c29b83eb058e096420b83250c4201143c28223127603342eb80fb03e622f427a87c1133229aa056c24d015a0cbc05d8c1e815b0aec12c8325106e20cc4db8621008a02b439a851d162a065c3c1885b10ae15bc400853b0bba2b9a0cbc51d0e6a13fc49d893915e6175c0f984910e662a3c23b85af0b6207940cb897d176a07b45338aa4917b195c1918911117a02c2573c543127d02b627f8259064a093418c83eb0cae0c0c4888537015a2ed4166821d03e2082425581f288ef1cd423b459f8b4a2c7c2cf41c7824e0eba022c1c7008a10ca0e3c04514ea2a620bdc1c702f510ce54c883515cd076e21981db08a52e8629f84848ed724441a2427785e209da095c12b0ed52bae28383ae83af0d740eb493d952607645cc40f5892e1ccc07a8a8e8847208c26584e51641016e21484230a1d0116022805b05820d4c1ea824d180e2bac1d742c188260d4c163405b80b60b0415d8ba10a3a1cd411080450f0e0ae44db893d0a0e28b4486493d936e1e1c53b841707fe0c9449e8338945b24f41888205068a2dbc27a87c10fae15f42eb81f3158a1fba49ec5dd12de24f23f1c86f03ee17742a145b989fe0c443ca8a551131016e5d0805b0a3a1cd41108787106224143f1893b104a0c944c185dd136e24f202dcba1175e09341b4805b168626dc28e873504421e1c4868bd50e921d642dc8bc1114213d447888e9068a118442c893a8b731f0449d893d104a177419281f70fae260c516885d10b216e25eac51d0e6a088442987c1127624f441285d70bba0c944c182f110ba216424883ce975f09345d0851d0e6a08840228787136e096458a8325175e0c244888bd512de25b449c89830a76175c5e682f097ab1e1c49d4bcd89221cca5d7c2210f0e23cc40087c112752eae1968304974330fc1248a9284eb25a44b5827497332a4c216811702e12ab6549842d15592bee57d83c0837b0edc0de448d8bae24e2166c75304b902960528b98808b0114166848d0f0e0d4c56987e38a561cd43f182210f81123602282cd0a561cd43f18221174209341ea848c974326dc1b042cd808a1cd41268787059a0d4c1fb851d15a625bc11087c1178223cc1848911106a27725a1c32f18a50b3612683d5059a0ab415d8c0716860eba166c045049a147439a878704420b3412683d509190b3651189b715e60b325a1cbc3008a1cd43c3851d04422bac5118a778ee62bcc188476b824607c2166c787106a0c443b982cd0612292c383c911130512365758127075d0116022848d0d5229da246c2491525011618c804500b60fdc1b4848c808b29d4126883507aa2d0c5118ad7152626dc3c38939019a2bcc582862107d603ec18f8044891b02c445643eb809e1daa022ca931446286c18c88350cae22b44888537016200040fd8a4b020a22944c184a10006123426784c107d601142808a190b4a1c1c07a854696870d4c57583af0256048c1008b429733049c0e88b88971b060c3904b4381620c8a595cd15057d25864b28b2b12c105564b781550af9177e05585df074d2ae66f387a28d1730ac3458ab88fd319746d746e58f0a1fa232cca930bee246432c86e5021a2d0a5bbc32f017619325adc319159d2d36272877e8b27304c2c9468386221a0c29f4b4b839e069a5a1c96313ca21840fb489191262d0c4484481921a120259dc79d121a2a2a39cc5ff0e720a6a4cac0ab13292ce6558847496371cb42b740a7814e2cea332c7550cc92c665b28dd0949b000c188411d823a1b7a232cb1b08c921f65258325087118a627288a110f908c631481f3095e1d4411844f38efa2b121d3c69311661b0a1bfc75515260dfc2fb8919149a13cc1d34b15882e288c16342a59496318a14ac295054917a62fb85e89627))) (q (q (ReplayFast.packedGroup 6 0x1c40808a9282a31394510410181662a4439a8537172202f405f87550c5608842098215059e2db415d88e3067101c65c8841309fe1d540cf8537034a02cc54887350442054405f82150e560aec18f8a5708ae04042fc816f00e21b7c0ae86ff0df600fa5c8ca9914ea10ca34ec69d17051eb628087ac859b24341664b8b94ae292c57e4b8183ee2714074866a87a3129433b80ee85e707341e882f296db295c395489989ee228444c4b67846e2eaa5acc9d3134d2d5e4888c3c934b274428489a4969b27443664ae793b62f9246cca910c2e271446c4791952217844db87d905322b9a2ddc3110f2220c42dd494995260fc427b8a550bee252448c81f70f821e544b346599526295432c4b438ef607ca5a0c241038d2cde1208c3887a70f141e98aa2963f0da418f47d98bc226dc3ec48e393a609f2470caaf08e921764e882a48f9b271437b4533800e2a42116c84712021f34299822d14e6235a116ca73045912e625c860e8c5b21740fb4123839e0724091859c845b14cc47187cd0c5a2c6c12088e10f3a24044e889ab077212b41164b1b93a2267a19dc1a717f62c6a135c237067508b6401880f045a0a441354b1b839e2e4454945338132025c29946e7949629bc59b86e691c729cc423890111c61f3404c80970a66235a588c4f71142293c41a8b1116cd0f2652783c88ed31f243b44b0395322c0c1fe43c9906a0f2257fc19f02b52bce31585b6957f185c2db46e591de12744e186e4957b295c2414aa9800e2a421b6c4b113c20db2540cc270ae5153e54c83a90a9d086646f84df0431124e15e8492845308a45484215842a2a6208cc13502321b7a134cbad0f0e09a2510c0a3016e0c4441a8874928b12544a28a9290c3030c05180b71699127e28f890508b1093e0548c9b049d0bbe24f829a81eb03d454842d585de2882165c35d10c1094e16582d4825704ac129492192422a622efc0c50bbd22f634f88bc91631cd44584059812a01620b4c14d02d1075e0eb8a9890ff20dc43f443988722a62378caff15311b6606186d8828b20cc0a2421f906a087a233ca9908ce0fe21fdca990de22d5c1fd46e18dc22a4a238c47115310d5e1ab8c1c83b71d0c0ed475f8ebe2afa53bcabd1531148e41b852284ab20dc12a4631801e18c2537cb81153129ae12085e6826317e4098866a9483185c2e0405d8b5e2c6a026c9d11929009e02e80270099135e3e081f70f2a257a228c4d708a1140e3c381ff0a0528be39a8738945b107c1094a1b8e6a03aa20eca5508391d9e2ee8256880f28ac5188aa481b7184c2f685fb0ece036c20341119526072408849fb82ce0e3a4bec9b7015924e652588969037206c4b248c58e8a1cd40d548bd94ea2762190c757064122c63a28a7c9127030c2a846918d22151a430c42d15f121762ee8a808b4b030c05789d317a5154629d81f709ea1692298c4ab0a621542135cc2704d5216e548873f148121661268c5e80b3274402c47e397a205723e1ca5509ee2ed23bfca910e6a184c54647399522184c5d2470998362a4a37cca250de51b462f08a25127d198653a8a9c85f7175c17d4657882e289416342cf9532104c3b882cf06cb048408083648c53160c33d8a90892732b45488c9b0cf6124a25dc1b5082a2e7a0b3ca91092e18fc31d8743097505860b3816104ad046e4e9811a864b0c9452783f88bd327844ae421783f6085a2ddc90108fd0b762f08b8a820b211c082407195261d4c530404380e2010c16e45b793a62d3a11ac1f1046a2abc5b6456f99d22aa468286608ad317e42fb81708abf27842f443df89d2237c2b7430192021f2c3ce8802805b24444828306805700ac016830085ab0af41738cb50b0633ac16a83df053513c6477862884eb1f0413a84a70b41127e1f18738893333dc517448d921a13d444c425383e2094c025446591de12f2228c4f1053901ae00682b300d61be2221c67b1521045654981f1022a05da215cab117f50fae3ce8c60879f1e744868802876f06d4537429b857a0b9c65a858305be12642258ce107c60a6c62685fe874f0c942168a9309fe065a1cfc911065e214a1bccaab0679001e126800682f723bc24e8568800f05ec0038a99149620d451186c682f705ec1a983d5024e0ed41d742f3865a10ac368428b863e2d0a0bdc17b05150b0654c8a4b0d8d0a2e003843285131e0c612428786520c2a10cc53b164108164db819083db11b43d241db9382296a0bdc1ed0a3a1cd4110890d040a0da44db817b03b508160f6890d0e6a14741108205136e05ea108c4df164108164db820483b70644188834509ea07dc0ed8783145a0c7a102c1910622260c1a28325149613d43958417015907b661f82491525079610c8289050d065e50c839482d305a42328860832317744b7857c8227070c45840b189ce0e9a003c00714ea2a62027c5d711c9001e53c8006808b29541c4400794ea001c1a980b106d2044c15d8c07063e1cd428e8221136e013c1268045073e0794399849f16c60bcc0174113800e0d4c1ae80b1049a011408987350a3a08841a9835d13320e7c5338991131629c45ac81910b56132c0cb41918e660644248855f09be108c09c81f283cb16ac0568b41145a24320edc7c1032f02b42be88250bba0c9401f411382261cd428e822114ce26444c58a71027207b442c842282f7) (ReplayFast.packedGroup 6 0xadc14543e78e9e10ba123caa312e2091a06ac4eb01a90dfe1a689d486c314ec22f41cd83820734551435f836a06aa1acc83110f50cc611c845685fb276c34242f58cee1322160cd031a3109ce339825684bb1d3c3b18aa484b7240447a424f8eb60972117c9db16e508361178c13188507e605181f883fb091411c8a8a83f302ac64841a393a62ffa0cfca7905fa276421d869c811326dc0444195936e113a0c6c4ed06c105fe33d8a9080ef1e540ca819304e501c63738a988033006429b80b3017616b4038870b132901c639980df0eaa215200cc0bb00ee01c400c817f0186063420b8b15144620e45b6803e831b1e0c4b6893b152105fe3aa8c4e82f3105c15d8b9c82df2c94549415f94ce1cec52d415d81d220320adc905083905460fb88b309ee1ba209bc911120a222a043c41702a102162f6866480f71d4c4eb4079953210b4233407795a21002023c331153101060fe81f8807b28bc548401980322a6453a883514460b0200cca910e6a067c0388359026e006402080bd017e0d8c05d80b3034614dc01e804712da0d7c3e087590e922004474815a808f0104011801d041e15f406680470afa175c107841707ce30bc4a0810b08ee1df42918be0808f05740c684cf00922a4c0fb8a550b4901064db8a90807b265438d870b01e9006600c87550a6e02ec4ca401986b202cc01e8a9300320014010844b008217e40238183009217b40fb4041816602ec00c8005017e02f428383630a6e01040fb8283189e01dc486875910a501de51f871b0e161c743a4880113de1722024c4e502dd011e05d80bd034605e40bb808507ce021c03c8afe808325bc4e98c08807b006400280bb017e02f41b1853714aa057c01e853701761d4c4ca403d83ee17bc0bf4019817602f405f83630a6e00f40fa801902be29542d2800303ee17bc0bf4019807a07d405e80bf06c602ec2838137034614dc0238049041a14dc0d18359026e02cc05f80bd0176112c01e81f5008e01241b1850707ce2bfc03b807b003202140bc85f913a60dfc4b18040841b05dc2fc89d306fe258c020415f8ea611520adca0b08c220040f48a5a80932a4c00183630306057c2d2825a808f2a4c225803d03ea000c05e80bf06c602ec28380b306b201c40d1819f14ae056c0c18047104a0124412828915210126127804882b7295c05d81a302ee17e44e98c0906fe0102024ca91040a056c0564047863e0fb40238049010a055c043807980f201da0afc96d12de1f040adc53b09ea2182020c96d12de313a01ec359016602ec03881a30a6e067c00d820d02b6295c5288a55152613442678041007a057c20b80cd05ea1c74548899512f90bd629b82f51521056e05d8537017a02fc1b1820d02b605fa17ac735136e076c5bf417f8eaa274c4ca8ae882b7056c0bf85f71525056e2fc820d01760d6403881a30a6e067c0ad85f90036068c01e85f70e11056e0ad815f082e0f9c066804705ea05dc55887530a4617bc2fa800103ee14f425081f2889702f405f836310fa16944e980bd017e0d8c43e8507089625bc4b2879c889702ec627871b0e3a2f0c2e4435f81760d7a1bfc71b0e3a093c4d3435f92de313a12dc9d318121d5462d865f0a79093e4db8a90826f18ac09b80bf017a0d7c1b18a9914ea2d644db8a90826f01c44e98c5b0c560d6467082d3195a093c67682db0a6e02fc05e80b30176306415e875509260b9c4ca8cb5093618a42b7844b057e0b5c12d872314f229d45338a710cb2390454c8ef50a0e04dc27d872c826f0dfc763849513a6316c751862b098e3a3c2d5853b099604dc2d28c0919ee21f42f9847d1c02164c2ff8daf16ca385c300437f90aa12c212dc0bb0a6e1d544ca80bd017e274c62d862b0dfe096c3aa862b06d9096e1bf809509f6096c387854f0a0e1144392871e84b7027404a80bd017e274c315853704b62a6428389a7136e2a421bfc0bb0dfe0d6429b8755132a02f405f89d318b618ac0cf837f0c56141c2bb437f9532292c1bf85a50a7a07dc29d84ab10a6153c1d481f311fa1c3c36380010f36105c50f8ab112ca257402384610c921a7a396c837176d1c962d888fd0b451c7e3968a0b103511463ca81f70a761c94228469f971a05721acc3590e461c7c34f89d3134e26dc548481b9036269a34fc3590d3e2a641b48367156119162f086448f6b1d544ca4359817e02f41ac8507153228945258b0a86b30d644ec4725911222142d146ff94a21d644e78c9286b301c45338a710dfe0d6426587b486b31bfc1ac898f017a02fc53a8a9906c629c4533871d0e4a02ec059873100e214dc12a86d70e6623a40678863030a215c42f81f30bb204e44a5894f09091ed651b8c2f0f6a15f2431ca37185e13a44a0886308c214f406f87c10e0605ba37fc9b715210d663928c0c80e301c437f8a9906b20d6c55846ff817a01c405f8a750ee210ca330c9d318b50bf631589d3133d01c617e8071048a090453a862b16350bf603882fd0429115e1da8a38877f0ed41ea83ae859f080c55841a5876a00941d7416f8b562284476415194ae293c3954101818602bc0628a55007d036e41a8839042901c654889b7034a14dc0598b9115221cd411080bf017a01c43308a030d5e1ac44fe883514ea18ac4e98b59077e1f441e386d30a6628e406d8025007e1e1c105815080e3)) (q (ReplayFast.packedGroup 6 0x38ea005c00b05b51cbe77987b68dd73bcc3b745919dea1eda23ccef508f1161677a876e853b13ac14e45398b221612295c52b0a7119f644d867c877f235c54c4051846e01421a5c755077d0cc61a583308c3f149c30f45bb815e16ea364ca3916010f361a583cd0d91177e48683ea8b3f274452e41bf82ba06fc0fb44e792b2256c24244e1921629c43ab86ea88d32534234432793a618ac4d3424988da1e9a086c55d01cd02c65488249136e1cbc2f0862111ca2ee44e885c10962033c3e48c0f146e02c427083270b9a018c2fc84e70d860be4086859f158224341f544e1952218844e885c11772033c55940b1946e2a444db872f0bc218844728b3d016213842ef80628b3f243427384f50d86047c2cf424984922d022e9c5d303e52d065498693105902c606180b0861b2a4c08b830c965f13f44464b2781f218e2135c313055a25d4016826a939f2a6415689ce95c32394576461f8c3e2b82364c3b5168103ee1b480fa86eb28dc61787c10d910dae1ba836b07fd276634f89d90f451616567858511e62c82580cdc316322c02592cdb91b9a180a31ec7e90c79008e01180210ab12c6e05180ab0c852c2e06180c50c85007600d801d0ab12c0657a87e90f552bfe64d82bc938f29d42e44213938e26b41094afb86220a0a06fc0e301be2a3a574c9d118c91a161a68c07079a0ed43424adf863e1c2a56ec7c1034510461a684108f432a6452587a08e3718647054283868a10c42da414d8f3a27444b2814d05051c061a981a48b8f22cc2e346878d0e16bc380871a95ab072400c81ae9283250449f49d595320d7402341ef83de330a208c2ad082227522e3c5c703ed2b462ba87a2924b24942474a39963228e23d5cdb70f55160e4e885828c0b252c191446388c618124abc91d12ad2b1e3e0890895671da413b47ab8a5e1eaa11fc23f075d2a9e00c8d208a73240429c44439b5e110c14b4a8b906a285a205c35d08152a261568313160119565498cf7092a195251cc68d15e928be24a8c028f331e640ae4a1f87a200fa180c9d10601273e20882c685df0d4c17746eb939e2944375438d8c260e32426c799109a1076486841c941723cc18988728c1b36e43064a03839e1d4c0d343dd813a027c3e841e594960ce2028c3dd00a20cbc0f2456d952615b438449fd84822d6a4f7cab913b21a9221dc2bd08763272169ccad05a51eae57a87ab13b331046e6484390862b524ebc51d1781270e24b8396937309341ea81c69357073c3aa81a6931f0d4c1d740c7818e13ba2c1c509165d0af615e858315122b7c16f496389fe218a4a7c0bb03a2069a4a5c237048a2cea4a0c417144a0ff248bc6170b81242652b842d12c923f64bd84d880c707dc3e0806291db125443048d7875201c2444c4f5122d1a0e5118835158d19f644f867d0d0521fe1d98b6a88d32a641fc82bb08d11b2e36589c48dcf10b43734863921a2ed22ffc5ff0c1d218667a845c853f2a4c67b849519fe2caa0c3cdaf15ea1eac14f8dcd0886061c6db846315f5036606c858315122b7c57b42d3901a32d4544843b193a2bda130c2d304c10636421818c8f5737a455347a39bd22aca352cde90f451a7e6f38ab288a32d94228452f96ca374a23ecadd08a10afe68b82be8783345c1e040a9815233b2223c0a919dd002e054800a845308a423e42bd857a111a173c2bd05cd036606c8446877f1a6c34f42ef84720efa118c6a70d4a08c210cc52f0431094e12982ee814f08dc053445788ae2a622ddc0c50b751e365258b6c82470744091470b869a1eaa0bec83702f9019605a80648b43026438540e78966073c07385a089f3210c27c46ff94e21bfa0a2c7bf0289016604b805882d305a454944f3906613ca34bc69710fd16ce44e878d08fd035e2d980d690971e1c0d2426185b6098241dc2ab155513b635d86b70725098627682609037276c2ca44d38f9e134a025c2430095203606c82e68f1f2abc40b478994ea194a269c4ad09a50b065498cf7092a0b02090c121102d1e0627f8a5517dd1d6637780488c4b12945d344998f3a24e21f1c6250eaa0db2157c3e30931019615780648e9327844aa406b802601aa286c5f30a191cb618c824106091ca60ae89b88d1727845f2827d03ed126634584988e430904191471f93c208c238dc73d0e41121e41984868e1f21c45a988f306111c2e04f83a9158901e603c8a988df712ac3aa885482bb057440146038c0615d229cc7cb1096237c46b42e98a7214ac0d342818026003417482808dcf1054371c35d080518662ba878f18821862053c319014d1a7e3128728806300c40f842a195261d6c2f882a08d3b25fc41d81f689f31ab427c421392d2084a342c241075d19c611c8127077d1996122824d1675197e50e84a50ce119664e181908c532f9459389548c031d1439781aa8bff1bec0c18a92870f2a444db825682e30e1c0b8407986ba01e22d4c9690a7d15de20d87c08a9f1294264444f8962113a29bc319046e242221dccad0cf610ea276c56f0b4d1346549818302ed12865578bfa891b2284246449b91e622b2249c49308f911de4e989aa88cf2a442488a8e88bf1e744f08bf288af104c1a6872a88a31e043c48c411ba10b7e15e82de889f24342d4444b90621b8a21dccb50b05084646f8525042110be41a8c8a87db0d744af428b90b2) (ReplayFast.packedGroup 6 0x2adc70f8e0b057e15d21c8ca6b11ed0afe4578642830f1cd454c848306a6295c48480db023624a449582510ee62284411417f93c2316c3aa817f136e2f9418883a482ff061c4f0869500ca2a640bf8e010bce091459d417f995a306464e82df13c21a5403283910eaa33841c18ce905ce02a42b7829f1b860e746d78c1718b63904763800b05ae1e2c344846d02fe305415f43a5921a0f8c5b789a48723194c54841878a3a1d544f08c8d057d05fe6708ce919ee33fc54984951b86300c0bf81871c161e9c35e43218c5223d215fc4b100b224341f1858705e22322139cb6f0b0d07ee59588ed057d07865ce81f6827b05bc2ac406580ca1dfc032813d14ea1aa41e4413d80ca276c09e851d0eaa32340328a750c56288c549813d13b6156c25887550a3a2a74545873b03c207ec4e389ad0eaa1474258832110aa28f450941fb944629d428e883507f614f41658b9c83c3064c09ec06514ea04f4032871703f504f609e86b10d5e110c548413d94ea18ac3628a23106a1da462883fb0bce29d45488735136e209c2008251101207842a2813c83f7019453a8bec826b276c30b862880cb019427c813483cb07ec384406580ca2a4c1c889db152219dc24b861714820e1c3bc8a8f0f921f3c2eb88c503e6148405d85ad121a1f72032c06503ca2a444db861704e601945498a910722276c52082450176072c41a88c50802288c18888091946244424c427384e60f621c8ca9103ca0e9430b8a91092e12c433b85ad0992207440f8a8d0e7a1d0c1c88835152229a42698769070e14fc2eb898111210e96548861700ca079454883a507b21774339838687b324345118835173a12c45488311101215440fb87730a8a152427a877d151e0f642cc83390c8e27fc23d42738bba09ca1d2c1e51522133405d83a50a4a073c30b8ae71521149654881a70c5e264431443a580ca2a445118241106a2e742668a4f01760e946518b11122221b44e285dd0a4a073c30b89e28a4b069c31783868a1b12a42fb87490a1a18bc5a543a594462a4441a8b9d149e1b6440489c50c2e2a442ee85eb13c6095c3ae874b138226fc29f8891074a1b3c307450d93c217dc1cc44cd952202ec0328a9303960b14462862f151a090441a80bb14461334651891108020c4424c44cd880220220f2ca9103ca1dec5118835149e285c35684438a1226dc5d4442f9d2e1d942638eba83cb2a440f289db02950ad609780bf034d079603281e515220ad44868a23106a2e7425889e107ba10bc0e78ab50cce166a217ca9100ca288c41a8b9d0f3a2a4c0f28a4b091a27141ee842f13c22434258834309f616d45f342b595222a4c05d81cb0a1620d416288c50c5e04bc5468241144629bc56f89b7063e0644655880883cb2a4c0c984b115222784162862f0bf62a4405d81cb106a231454681e4826b276c2e785090eb62c44635406580ca04d453987cb12021da417e8525044904d6548813500ca276c52082b50176064a15ac24517fa11bc48886d50a1a240c54a413595220ad403289db1482110c05e80bf152604d420a842d055a311209ac9db0962185c4d7813488871dec27c8508870332b422142b5952212c403289db1482185c5fe89af026b17ec09a41938a1a292c0a681930a321f4209ac4b113b620d43ce8a4b121a1214402886b06720fbc40f853e80cb243409a806515ca2a4c165883514962cec4cc84cc826b143459d86d509f61422032c241062614a41c088350176090451d8313056a019414082ab1556069c0e78a91026a1d1a294ca9300ca1b84548438187022a443bd85290f8e2842493c1cf118923de3aa851d15322654227879d0f8221f41f6884e915f14743aa844f89ea16ac2274297950e0a5a0bfcdc319c22c940bf8654914f3a643db427f883e09fa135c4b1169a276c3ce8b3b18b62434135811b0a1214ec29087dc9077276c05d8bfd14822a423f9c4c71d7d1b864ed87cb14e60f1e4db83c6829726dc30b89a6826b1f243e7861713b62a4c3bd862907ae293c28484fd143a0dec44886e10fe604d40a581f68c7b370c31e829680cb0b14032883b159d1d1e5498a4f1522276c4db861717522b9c49888f713c6298c0fb872909ee249c3cb889107ae1d1c45788a7083e119a55fc4c70a0914a62948b428a230cac288461f895e187a0c9c4b113b61434525879d121a1f4440287dd032614ea331c0bd017e198a532c24112e9291e156870a887717dc4f084b10eb60e621c1c2e7087505c61c1817094732c143be87908e0b0a642e445258a4a112a1f7ca4707dd02c605880b30e09211e54c884714e601c250eca4f165d1a7e418869e91af30d476388d6887b299421e49ef920a2eea4ecc5e1136e018a2dcc905106216e234fca550d3d23764db8abe91b3300437a4899848a245a3a0cec70c151bd63258479147118e650e88f90c7103ce07988d8887b23743a086f4878b227421e41c7878a071a34fc79d12022262153c69f054e276232ecab913de0a9e32e82a6956703cc5934a5d856e04aa20ec79d083928e62c2829492b7387c58d842092b3326c06c48d78b223afc46b8294888324344c0844092170bc448a48d78c161612375c6eb05291ece74b87a88f17370c3c587e908f90b6616c87b28f6f0b6475745058a0a1eca3d4c5051d5d1dbe7128e3a8eaf388c3d442db9c46))))) (q (q (q (ReplayFast.packedGroup 6 0x164676385908c473b1c39746079d8e181a30dc6a50ead186655c87a68c171a943d345898c321e8a2bac5751c1905ce2d68172851716241454269953609a2260c4c117b501ee52a807a87330e6454c430186022a62301ca4b15790fbe48783ee887b26ec21e45f185ae1e2a2b5c7e70fca15aa2e7c831183d031e3ea88df1706137c063458f95221cd45468739101111c623881f2861b20d45118a7515ad0496549842d061a1154092858e816b20c405a44c385e209443b0448b952226dc51b801e816b122c05a8c1e841b130c11d820c8b9b2a4424b869085271a6437682928b3f2a6452785290752167a2c6c3e10a121632295c73f0a55007e274827b19660c7200dc01b003d08c611b830f046112863d5881b1b5d0b3e55583308407080c16784a0850302f414045c9918a2a322dec8c501e903863b480e08b3f2a6434c86f8849f12ac127458d93da1e5c270426984d221d2294ca910e7e14a2270c3e109c1160e4db870485231294148424b83fe092a2a7c4911089152633a86790d95132624b84c88a5719dc24b864486c3125c1b045298c462d72292c96f13a227ca288c5ad0a9d08a660c8c2d150e08a2238c5f108f508ee54885d704750d46344891285572a645258a23106a11c2125c2ab04950b3e1a882ce85eb288c36042918b5a0a4417a450b8e7e178417c44f98c4e16f2266cab70d1101ee34986ed0bde01ea0cdc53f0999063e0cd818f090913864e481f2899b0b0c43b44938a42147447f42a395fa1094151436394ee3a3a05cc9f10edd02d605a80b906c512064b78c5888df2e1c3ca890888db2414429445d94ae0fb2126c7450e6a1dda0eec24d03b9115615b82b9155e253a221ca790a5510be310842e82b307cc2848158885f26ec53385c887b326f42cf437f8a7625dc1ec40178826005c1bf409f813e160a1fdc51d0e6a08821aac20106aa06920dfc14d01e214240df43f783920ad21ecc6350a750dce1b9853e8533089c14c84f909be2a4c30d8396874b14741d243c98b5a18da1d2c75308a90e7642685f508810e661a982c682df05bc54943918bee1d6c312422b8f3a2d5a0dbc1b70455005e1fb8365002e0ae455888e085672a64159806b12410e361a986708703253c6108c5e860320d453742bf8b5a19dc2a742a78152002a150c613044e069a14fc0bb065e11ba14bc4f508b10a2e2c683470b3109fe2fb875b07321294080866d09b22f742c68bc084d7012437e841e84630ca418241dd825a04bc14541d787a2249c65941738b7214ea0b7c6ab054104f605d8a88826b1d141104079938a153a032cc19185a0a5a010cc1919360b7a00fca930396007c010816f15b615b2026c04d09620c02026cdc318320b9c67080a9070615bc0268d210b4e33a409a8ae519ee33fc549849518062c64130878b0cba1a246168a87092630ac6dc8dcd0c060a9c3d38065195a390409e81d700f229dc7008e171d1e382c4898b351c3e0b8c55b8e970f6e2afc3f986f51522326c33d863d0e9a05ca0ebc065009a30641738ce101520e0c2b78d210b4e1a2409a8ce915ca33dc67f8a93092a300c2498c2b1b862c64130878b0cba04f47208a991d46131c2408e1703ae380420a8a65055a02f405f8b7c83af1a240268d2119c230641c18ce9026a2b9467b8cff152612546018dc305ce02a42b785a7163230b45438493185636e46e68603054e244c130878b0cba1e9c17182e50f6201947058e1f156e1a0475f86f51d763aa474c82e10e9a326c1c0417385c21d94596413d9c82370c58c8db91b9a180c15387a715ca2a4c763813d0de229dc7008e8f1c162cd456482e3152629dc7478e41098e14142c882950b0a182c75f87a91d2e2adc70b8e1e827b3b1c7208a990d7a382c700887d04d504d609e8a91026a1e7452a8173034505fe65381f6827b0134032813d1526072c54c80bb056a0b1428581ab063e0eac1638259121a05041f5850105a904f609e8a91026a1e7452a81a302e71f0448687c2827b30641738ce101520e0c2b7804d1a42169c130806519d232b45498cf7092a33fc6018a91193619ec16f865511ba1a2470b8dc316322a645498a91164a0a9c489878b0cba1e9430b8e4105c60b940eb8a770de210b409e8e8f1c0205fc7058daf1c3e131c0b98ab70a0a1d3474b82e10f6e10bc3f986f483af39047638a990d7a382c41d8e00830f3afc46c404d952201341c686130efe157c3a880651532276c3b486f1030e0d740ee81d6830f0134291818683bb0c442af848b16ea2e7440481f711d223c427b88911486294c36d827e83af1d441188948830f1da431589db0ea21e742fb8a550e3e246c45f82310b9a27cc49187c1181a1fdc3e1404d809a019454c8187152601e454887350efe0d74245842d0e56105c5ce81d7066a31442008241056e0ae4643831115b207743b988f30f0e009400c8aab0a221b7443f83ae830f18ac548877f0e6a26dc2008311074904f6087813c82ff276c2ca404d8c5631440bf806515320e445488e4119361cd40bf8401009a266459d404d89c21da475184c70d12385c6708c19070633a467b8cff1526125433d8cad05be11744fa82e7015215bc14f8e011602244c6e18b1900160b5c3c5865d0f4a0b8c17287b102fe1e744f08065009a076c6d781871b6e3a3c6e68c351d7e1bd475d8ea91d2e) (q (ReplayFast.packedGroup 6 0x1db4503842514c629a419683290e7e2474242895f038a0dfc399849716c626dc0fb83bd02c204a447d42b38056056409e8237055a0c4c28580c117262444548873f152626dc2f089d10f3a0acc4b7896d06b60a5c0fb435b894e2acc4728997101d0ace484894082b32a4401582ad0626090c16e879d121a144c5c58159139e198c1ad8bb50a020aca289c9d11522142c28982451481144e01582ad0626179c060851686a3115c1a882e2813f027c2c1450b89a22a421a7cb35069d0b7654888dd05b9138e11b8b628997053439442dd80560c4c5488a930a160b7426584e1048a08dc59d44cb8a16298c5348a9108df0ddc1f0873f0c2e274c52089b70bc214ac51286f70a5219d433c81f3030a12242bb894285bb00ac189861713a629044db85e10a56091416e8a99055a179c18480c11222163414b87c103ee11bc49f42dd936e185c29585e106ee29a453182dd0da22bb40c284cb09c61cfc1f0859915c607ca285c4d11521138654c82ad0cc60c0a268c9d302950a5e2d58296897f0f843e8424384862dea25ac60d0e35124651b897c887b1f4c5e543df8d12182a1a7c91305c6115a149ca370e7e28e44be85190d2109be3d086a10d46142441a8a4b0f3a27442748059079e21442d08863090a0a2c2bc885f1641056652588350f3a27441f08059121a12341378a0f05262cf42848159069d09be41a879d1496123448689d10e7e13a454981c910c61404354814d16aa00fc39485f90d22125c122826e869f1e640fb426f897e1484655839681ef283c1028a3704de166407b86910b8d06e674784c7037105d654c8a290e7e08143ec826f0a7605d428d8bcc82eb2a6441a8a2902ea2f1c52b86f282eb178451b873f09d22f1c361850b09a205d42fc85010692144c0f9419b8bc20e1a099c8df06361452015c02b153220d45488617026600ac54c873f1452066c18083df131209ea0cdc02b15221cfc0998a990c2e0d3c514819b06ee13a41cb890710ee12440f981850b961cdc44f889b0a7e097434343df86ee1384562885f09110d3e1f08a98826700ac54c883500562a645148a910c2e1cfc1bb8133069e16642a2848910be0c041888ac50cee26242a3434f8e7e2a64514869114960c440c784890a762f3442842eb89621de42b4866a82672a641bb873f0c2e28a42748397092e124454b819b05d6241c43b834f03ee166445a88b9030a172c39b8549154a0974099434f85d631fa0dcc5050f66188c31a86ea83372a645348a450d8d00ae3c98a910e7e1004548873f0056146c30b819b05e217cc2ea83490bc628dc4db80630d6a01220cdca910e7e00ac30b834280db1cfc29088e90a8a23c40cd861713a629445c58a3f096a0ae415b874f11c20f4403689ae83370ce447888e90e7e147c29085190c2e32cc2f189b10baa16643e88001090e126c44f82b904ba23841e8402b95221cfc30b802b09d2190c2a788df106210f41ef81b90b6216bc13d866913620d3c0cd454f8c86185c4e9854f0d32163422a8b8b02991a6605d86910c2e0c440dc831b0a2a016459d879d096224342c08b6f057611542c385971129153e39f84010d221cfc0b688391716153c3ca811b0a520bc2334c9b11376294451f825d0d0e236a2a7c53b03ee1ccc27a849108b20bc4442811a82db28dc5ce816c83731a442748b21178206e441c8b8b0a9d06e629d85af0b620c4439f89d309d200fc18e89e910f2294451f8a350372284c46d8a2c8c871a444e982050a2e28dc520831101762c144be824509ea2f0442b876b194516362fd8b0d04f9153e4e984e91642153c29d82f10be6279228bc691040a28dc4db85e10fb225f42be853b09ea2f04024851712d2116447488f10e061a6222bce8f098e190a222c11b05e100ae21684450a32146c290851f005628dc548873f08ae20e45a8883305e22bf432687910baa244427a89b70afa25444a6888e88af1114548873f0c2e0d0e42d8545091500ee4e984b10ed2109a015c4450a3e148421689d3106a28a45258a910c2e0ddc2c68599046e00043cd8485031e0a2c45089c5007619a45d381c911c216d42b4802b12220d0a222ca9108ae20d42224457885a115c486879d0d22185c51b86a50c7a2c145e0885711111ab64c3866c8b93073c2e4416d9522185c39f85e10d2a216c245838709ea16ac02488f111d215140b686790a2e1a6422c46ab8a021aa654981c917311a9651b8a910e7e030c5ce883915fa20dc41987908d33243c5524695952226dc30b8bde8d231cfc1104445944a2e741f78a91136e185c39f85e10cba14ac37b8ba50cda122c33a86790a7613d428b84448c7b2a444db866c89932a4425887ef0fea12344e2866d0b5a1322313c42d15f225d41408b708b132b443f4858888d7390423586808b8f1cfc2f085c6886f189c31e8607052a10dc2638eba831f22740c787728ce31d6c28f89ef08da19b654889c50ece07da2f5c8b303ee17ac37446678c0e10dc14a465d94c6076a31bcebb0c6d192e23181fa88e32c5c2384647816e030c1cf8ca302fd191605b80c3073e05fc18d83088c871ec446b45c78fb2171a119c253055e36e41194017802e29da148c497052116e605780c50b7118f676087408c6f3b0432544799d7e11e231acebf0e81189e74c8ea88c4b3a5c3b2452f9b7214ba21bcec7086d) (ReplayFast.packedGroup 6 0x33dc670804b1832326c15e404b9152300c05d8a91122e188439a8089136e10bc12287cf14e21c9c60a80f5009626dc3108a93004224f453b85010986175c23d89530af9012e7518149019e0c44209804b121224a449584230ee620e4655404b80962bf461382bb0c7624d44998772823733845958aff115101de07e80171b5e01dc08d8b33121a1e744e8851d152600840e4871d1522214c0fc85c10f821ff42ce85010d522962092cce1185a2564454849513ea326c11440799c3e0b9403c40779c021a2460c82e70056338405482c1054e1064549849519ee30b44ac88a9165611f470b81ed121a27446e1851d1c82131c08d8b331522326c39a83fb0b8208a44fa87ab0bb6244c17182e500ee2adc70f84211bb62c2c3f684010aa1046e3298a9081fb005c53a89d302962a4200bce011b5e3064173802b19c202a41608d210b4e2a4c24a8cf70042326c15e88a918061eac153841908fa2a440e48e41098e274c52082450d12092400b89d3152229040a58617136e28044fb8a09140e0bec5ce80b90991005e00b8e1712260b8c17284b5185608a41c08cb708aa02ec0928dc3159e06ac3268ea30bb60c5c0d8833308ae0a8c21040179526390456482e305ca385c70f8ab705b2164414a85850c6a1a043d98ea3002e3a3a05cc0590ed21102010c02b152201344e980210c561dfc4db87350e720c442e087f916de061203ccab700ef0b642c882950b0a18d434087b306c63a8a010c9d300422904548406593a6290454840219522008430b83d8804300ac54889d30296185c02680211532292c2c6879d0f9e1f243fc844105f617cc5028749071e259a010c07700562a4446e8617048a2a4c02684130042082c14f81b70626291c4ba888b10fa19842908911065a0ca42d2829703ee27141488a8d070e09c43a280cd07761f8a010c02b15262a4446e8daf009a091430b80210396317c05d813305762314546840102fe0c443ca896d0f061c443f74021993600ac54888dd1c822a4c24a8c1905ce338405482c119ee0e0c4548b2b1a42300c33d8cad136e008432a852f009a1a343068ad100ee385c344891305c6131c15382d708a2186c3048e010e36387c55b82d90826185c032874d05c2229c21b8ea3069a036c5ba878d173a132203bca93152226dc122813b00f212743e287df0f7e1f6c3f0807701f901e6548861713a600ac02688dd048a04ec14f858d1c2e3a3c549849518320b9c67080a9058233dc1c188a916563484601867b195a008432a852f1c820a9c16b84510d1a36bc3068ad10c362cd403c802b009a091414f89750c4e222c43e85210b4a244429d811a80f3326c0328575017101de24e861713a600ac02688dd053e16344ba8627111621f4290807712220a5c29d807903ed02e605c8e1f05c613340dc411b8fba046a09dc02b152226dc30b804d0276185c1ec413b827600ac54888dd009a2a4c1028617048a058c0e58c5f017604cc15d88c5151a05fc188879512da1e0c38887ee82c72a4c5488d210cf600ac67088dd195a008432a849519ee30641c188a9180636bc3068e010e363904026868d05ce02a41608b2b0a5e2bd43448ac905c6131c74782a705ae114430c8b350a0a326c0b1413b9532292c41a8a230512132207eca99152a288c1c5813b185e24bc07e857082c7385c3448e0100562a4c24a8ce119ee30641c188a9180632b42638daf0c1a1c6c70f8ab70f6618d43038667052a3aec2c28625149620d451182e1031e1d3403281630f3a12320a8c0a3112501762808b84805700ac0cf802b00ba22f454c40858a4e18cc4e987550956021429e4057913a015a067ce8f04920d3a03dc4f303e5017602e82ad0056006418988ad12ea091459d405d8056017403d851d003220e432689110d261d440a888331072148c1228cab1596033c5b4415182a22ddc11a415194aa265414b84ff187a1e542f5407b80561474015873109d2017403d815103d629542fb89d30f3a0e2452a87c113e507ae075813303d5054629187c90f9e2cf4548407b94aa17dc3498751132a01ec080815080bb017413b825513922a4213bc05d09e509560158c0f0c5609dc2f985d8846b1e7431589d3003220e4419864d1222200c2578c0f046907ae3ce880680bb00ac0f5805c80972bf41ff82b9056e1dc4557804a846b0bc42f985d883d7091400c851d04aa077c0f5813318be2b2c15c82b7184e08d4104850883d718ac3e8869b0be617620efc2550309017602e82bb02d906161f1850880bb00ac54982b30a3a1d544ca821f13a60064398849b105601744c4837515fa2e2c21684b10309046e3ce811b0a11061662d85a50a79017601582550a3a2b2c06786d70b6213a402e8755132a1bfc31589d30e620d2c54e89a703e60bc40c2887310f207ac35c86b3058619f418881df0bda183a159c2550fa20b24548402b8056237454841c59202117a094cdc3086a1622015c12900562a44507859e8057071401585e7048a27445208a90837f1e744e88a55037d07160948ae482c30c4c271412982522374548412982522a4454c83ef09a2298c237415987521424265412980560c4c16e8a93055a090c0ac8237115a0a04159820b0ee204a410e8365156104a6549802b055a142c548815906262e4c488823701820acc105841117160b7427082810486))) (q (ReplayFast.packedGroup 6 0x212c08540659522185c39f851b05260d0c02482f10d6a019202bc01f1532005c12089d300ae104c1a986030732036c15b82b9155606943c38a910c2e1a442c68311007e1dcc35f804880af007c54c8a9300ae049428b8a9080ef03f454c811b002e01dc1da820b1522185c0b0885a80ef2a641f783e109f22a44294861700ee066c1df81f30cea19e4531841b0911046e27c84be81fb005c1208281062610545358a65055a189c29080bf06122df40c98a9102961cfc2f0816280cb17cc2ec4057953213a400b89d316761f244ce8057163a16642f9836d0bca2a444aa858b090608141a4831109221ad43864057802e2cec4ce8a99023624344e9829715220a4c2c680fc803f005c5258a29106a007c5498835043e005c02b816702d9015e27c84be803f0c04379812913361ad435d86b70d42012400f859900ae1f34548401f8d6e1aec35a8835145213a400b824100922b841da8a9109da09ec00f855500c9059e0ee8cb682c7005c548820b076a05844db839282b32a7c3e089090ad1053614b85a50d29052e00b85070cae24443ec82970d29051628f8905002e26344c5844a8277005c10587008253005c4c58a6e824b005c548873f0c2e04cc05d8239065e173c245411b81761e7400b84e90f262cec02c8841121a12c40fe81cb131a26740ef81a7067e06ac097831f0e8a2a44659827b0a720c441394117802e045c1ea82391532049c50a821f1526072447f80bf017a1b4c0ba8a90822f2a641378a9082171cfc27489c3105d01960328a81062209a207ec017076a2cec1228a9115320d4c30b87930e7e2434274898d19660c445b787d10be617542f2863b05ee2bf4613883904d1033e2f08a37136e185c295858d00c502e626784c0816b005c1ab8127016900c6018812a816b10ac1aa8016813f044c0d3409d89aa246a04dc735092e03d425e881480cb125c0324089946e237c30b89b70a56274c39f858d0a3e20044ec408188d6061a03cc01704820ecc0e340778bc226dc30b852b15d901962d6857280a329d4341402b88c628bc43083c0802f005c61f402380b21da40f9402194aa238c00ecb450345005e00b88dd1521005e0118a9915221e2400b802b046e0a045498021149601441018b4d106a0072028c02315322a440158a4b144620d4144801c8097125c15f402b802e2a440118a9909a600ac534890d0f3a2a6452589b714462a5441a80b9093218742eb81431136219444f89430a4a27ea015c09f0136027422040239522005c01185e7048a2744520402380ca005c0158a93092a30641738ce101520b0467b8c2d12b222a459582a705ae049422880230d1a012c4e886f11d46385c54883131c82014464d8229185601dc6d786170b2901de2978e8f0c1a2b4430d8689069d019600b804b055a10fc4e88a570de21b340a68c8718320b9c0158ce1054e02a41608a93092a33dc616895911522cac2f88dc313a2005c02586f11d46385c54883131c8234846018c9b163208a46158129086a186c0288e8f166a0d42028c89909c1012e54980210096298c5038a691402005c15683130f3a243402882370182189c48e885d16aa196c13a4051921a2a44269879d13a200840258a0714d228044db888d090a140427d86a902b221744ab861d0bae25ac253816703aa2012025c4d11521008e11b8aa712e9005e00b88ef00462a643c28a2310862a4402880231532005c477878514462a4432e849d136a00840258a69028a20d4278829905ea2e7444d889f00ca19b420f87db0a21014653a86210419012e2198023802e008c548823b0c421cd424e846513a6164a011c017152600840e48a91093a23bc4da89d10b2a1ee42698227179e187437281ad0a4202fc05e881310221d145e081f70f8215ac32c85dd081a137c20987710bca29fc1ff4017802e23745484017802e2a64511883514962e7400e80171532288c41a843314d2292c54a8a91136e01643ce8769121a123422089390c3a050c2eb889f1136059c2928062803b2a444db89d11482185c26440179b5e30640158ce119ee2a4c24a807701fa005c00e8237065e012c4e8879d1522326c3108735136e194c15e85c111521fe43f78c0300462a9c0a487270e3a307c07a86470fad012e01580fd00ee36bc00b801d1c2e0cbc11b8c1905ce338405482c1054e106467b8a93092a046c23e86891c8238043d589d10f3a2a443108735136e17043fc80231d460524067804b14ae24243668929125a24ac472854306220e3c27288390e1d012e54889b70e6a188411b8a9300420764414810b070a0dac147836f04da09c461388f30c7612f42eb89a480470cbc11b8a930042076449e8a77022e10b40878051016a1404102856d149a225200ecc1905ce00ac67080a905820a9c20c8cf715261254010811b08fa07643448e011b8627443ce8c1700f2012c57a8ddb0046007426782d50a0202042ac810b07d61fac5e1848e80f3274460c82e70056338405482c1054e106467b8a93092a008408d847d03b2390470085db0f5601e42108ddb004600742678e17155a0b5475185010102033c2ac810b07d624243f5892480f3380460c802b19ee0b9c67080a905822a4c24a811b0f560a9c20c847d182e176c1ef8e41098e2b2470b82e300f1012e70b802b0ed21e744e88689152639047008021092a) (q (ReplayFast.packedGroup 6 0x148400c829702a626540e781ad15221d1430b8cb28247005c00f804d121a2be4427887d02be048c57c84f50bbd048e3e084a70f96299400c8521024606b45488745044105863e08965029225ca0afc79d13a227cc4848a9300b20e720a9c01702a603144ce866c82a71f040fb84d70f2a10b40d18a9280d3044c03441518156054202ac227152213642c681cf0b7a2e6a007c12d001e004c575405380aa014c56140d9936e2a42015c0d9195a19ec01540f999c2203405482d30ade32b45488c9b0cf62bdc32540df9522125c06f8a8f01f20d020a7c2bb002e0d743428a910efe05363ce8c3f121a2a4c444814596ea25f2094c83111be049426b81171011049641888df018702dc061817e810b1d5428e8163003e013400b824101860a5c3228085110a221c222411f8dfe198431589d30a3a058c3e081f709ae302452b8a3f0be620946178b9d1366058417840c782c6198418889d30a3a29e40b68145029a1f0409c80c6822f295c41240fb802e0d4c10a40f7862226a440440319526076400b80f70f8207dc0188909173a0da42e840f795261f040fb8985025103d605687c101e9032e4db815f0e6a27443ce851d121a1bfc0658bc1084625f407ac9091049020e11688d480c7243428e8a5507920b341d28481075a1fc43eb4057852e135a00fc01700c6007c5c7851d00ad018e02b8521002e147428d890d003e049c0d38475039e2a4c4f58a5509fe1d6453085f50bde242a02bc79d002e015c07b801f079a03d40318083121a30f454940f7802e015c120811701ee007c05a8a930d2e1d6448681be81ef007c03180f5002e015c486879d010630f454940f594961e7441a848d146e2a4434889b70159020e0938a7d07ee11d40a78153017a03ec18f8b7c80c72a6454a86a1022e1a8c011405780ae2a6410f4057803e005c02b8a91022e0164031821f002e015c1ae812715aa054c577406395260f3407b40578ed2274451b84b109d2005c02b873104822a4429485e10c4226dc60786c305f2216c07a8149184e018c377812502fa047c54981d903e617f416a8209159e020c52e4125921a049202bc0571062237c27484ef1142227434a4129981224245e44117802e045c00f84930f25045e5488117002e05d4094801f071a145a0baca91002e001c00f416d8eaa11b20b3c1cf13de2a4a06dcab7186a141406d41638a3a1ed20b0c7550df612ac50981e301dd054605783608253005c5c7801e822f007c08b4125816e0542085c6c918822bd206dc47912f2036a07ece171b5e183438d8e1f156e1ecc23c82950b0a18dc4bc8ea309ce08ba06dc63701b503ce54886130ab61dfc45781e081b7161414a40b189b6257203aca73029901c603880b100ee2a42038c07114aa03cc0588a910c2e02cc18c8237142a01d454880710162185c4e980da80eb22b418282bb12221d6c61e897b168901c60388a9901622a44079861701660c6411b807518720c1415d891101fa02cc0798071153201d4058823718720aec18c830512222d1c444810a81fb25ec4c1812907a2073c1b8407581fa233405880b300ea042a07ec0f3046e0c64549807115322a44059812518722d9c118830505760ae415b891101fa2a4430b89d30b8103f6058861701662aac22d816107a2260c5a3888909220d4c1d880fc824b20c405880b300ea042e5488617136e178451b89d902160f42038ca9300e2292c05980f3106a02c45488617063208dc514821f024a058c53987d50879058e182891113060f440e781b50355049611b8319149602cc41a80b113a6185c09280b3046e0c6452588350162185c0b189d314e60f1a0b1cc39060a0ae415b89111556260c22d83d0824b267c39b825f0b9629a461c830507ea24444c1897b015e0f44092874f13f101c60588a91016603cc41a807114ea211c5258617063208dc182891113060f440e7835e829b24140a64161836632820a6c51f089503ce0588a9108762a440a6879d0162185c0598b3b048a1f2c18c85bf060a0aec488816116761f2c12280b306320c14488879d0162276c5488617147e058c0578ae70952273440280f3103a26ec12e416382c62cec0b387cb048a02cc18c8305122205342df82bb0f9e02c45488a9306220d142808a51147e295c3ce89db0c2e12c44d7888909f60bac402858703ee170c3e8867903de066446d8b07058607a443d4161912e2474188889d1136227c0b0868b095227344dd825c82cf2cec3e5824501660c641828911029a1e744c681610f9609140598319060a16fc15c82b71556244415d80b1068a1f243e789db08b612c427d842682c3276c188889d02c1058e0a680b317fa2cea0a6c14d1521058625480f31009053654c837716761f3c3e48440829716ec059831918720c1415d891117ed03ce05180f28217042c47241298c261d5450f4125938a136425b81cf0b69046e4808ca48217073c30040fd880a1e3206dca5510621d6c48285b911f9033e700891305b6256c262402b95ee00aa044c0cd072501de30b89d30b1901b641a893880af015c3c9401f803e1d644e980cf152101962cc899480af21044238017055a21f409e86e7120a147c0a6401f803e0224548401f952601dc549801f1532005c12089d300ae147454886170b1a01942098a7706a6180c1cc80db056e0ae4611806d1556) (ReplayFast.packedGroup 6 0x47a02cc04d0f3a24344e8807906a60d741b3836900b21da45588cab011e2954501891f0a3231a2047ca9308ea020e0658a9080a3010c00b801f048a023c028804d0126024404181b116d62e5c1434083835e07045cb8287010502460288093002e010c54989ab0121024e028801f009a023c0218017048a00643e58069035a073c0498317061e073454980908127010c00b8019003e09140478051009a1f2c03481ad039e01544c6852106122444194808303822a4c4168a5509fe30f42fb824f0b461e540c486df07ae14ec07d81548123267445f84b081072a8c287844880d306c45b5805f972e0ac2028c08f0086010400b824500a203ec02f808f00aa010c00b824506ba0d9c1b48ab1195601a400b836706d22ac404781b1172e1602034c817035206bc549851d038629545cb8303005a054a02fc98d04b20b1c52b879d121a274402f8019187e0fac5498501039229f419a81410161017e3ce8cab00d21d140d88a91172e0c0c61f808102a2017a034c81712c62a4a02fc0f51525014602a80430082005c12288351446017c1a9836706d22ac465586d902462a4c048805080bf288c0478043002e091404983dd016a0064041864d0606017c18b8068816b010c047879d106a091447d8b970216005c41a8a4b0f3a12344c682450a4204c45118017016a29f45488135015904c64b18a92821711d4181815b1525024e1228533137223ec2878b9706520c243e5408f811e2a4c61f4051802e0d9c1b48ab100a206a2048ca0315221d1427f8a55136e25f40a882210c9a24444f386390bae0a2a047c40900aa010c0208017048a10940c0810b1446100c371883506a60d9c1b48ab119561b64091808f023e06a2047c9ab106a1b645ce80170e8a2a440988a91149610240498091011e265454685191156121c3be88a3048e2b4a098c98d0c59048e00b888309261d14548822112f9042e204842507f9041641a8a23177e0a9202ac0170082010c12280bb195601544a78a9103a2231408289990ed21f3c45280fb040a0c4408580fb002e001c26e80cb1525042e28482f10af504165488017092e12f44ce898d009e142202ac10b1522185c0208017003e013442c80810f8223344688245017632ac021812310b202ec6558a23020a2e744048c0b00aa19b2091c0fb040a014a085c0170086267405cca91049a2a32021c041002e007c096812f024e0c7c026804310b2020400b812d025e0c7c00f8127009a010c42c88cd0082089c05c80bb15222a3446281cf03962a4c4e98918817302e45118b9d0c7902e600b801f025a04bc18f80fb024e01340218859119a01040998a910f82081402940818146049202ac98704f9014e404817f082e2c543ca845d07f9010e00b8041044e0914096812f063e010c6558081144620d436c80b9173a014c08588c7048a32ac36c8b9d002e049c4c980548217005c093864d1222264c02a40b9952220d45118b9d19561b644e2851f0a820c0c505877d0b32175c1c3408180a6010c00f8ce1002e2a44093867b18320e0c64d8cad05be118c17380a90ade07ec00582d7185a2a1c1298451009a1a34096812f063e089c02086891c02131c07d8e8f0102091400b812d025e0c7c0218cab1522049c11388d111a6076c5e080b91526275400b812715220914096812f063e010c65588d31782233446380531326169402a40819c8219344888e1703da2cd4091851d1a420abc297810b12260b8c282843b152633dc24a89d504663a8c210808082472a441228cab002e2f040918a9113aa26344c985a50cda32cc493869c82472a4c27f85f70eb630f422c866f0f2a18f205cca9109fe17dc3ad85b9093e19bc39289c509b219c40b987c113be272c59184b880d71fbc3fe87fb0bf6012c3eb4053802e04b4097831f14ae292c1d583f88087005c096812f063e02f4283804314ae292c12c4043802e04bc54887cb025a007c093804d0a420c7c11382450086140402985ad08b21fe2029c0530612244414b8459176a1e5429d866d130e1632021c01f002e2a44093804d0086014c24b82bf0fdd010e00f80171522049c026812f017a141c3e581a1025a2ac4290831f044e09141848911052e010c27f85f7187a1d6c22c866f0f2a1ab426c4043962a2a4400b82271526010c11382450006125c252867705220afc3ed8993074204c40f2827080a7005c548852106362f04096812f063e02f42838b15044e014c00b8a91024e10ea029ca9300872a4402180c5136e19b2021c1f709ae1c2c1444041802e007c12282ad10fa0c4c20a8123025a04bc093804d027a01ac3e58521017a2ac40ce81a10612141c12587bb03fe010402189110f3e0a5c4af8c3312de1f0429d8003154211640fa875b0a02014c384406b802e007c0918127009a04f4548812f044e04b41568415062621f41228a65005a230446988cd052e057c0b1850109fe01ac54981f105961eec0208c230f3e27144af89b712de0e3c12b8003092e033405c4163852e0dec22c85ad0c79057e14b8a91002e0d742838c2300d6140423984590b5e16b429d866d18b626fc4e089df0a7d048e00b812306ce0da45588a650f95054e00b899d131a264c14b8153002e220c3a28a9102a205820a9ca931406247a091c017024604f457c82ad062621f412287cb14ca0c2400b898d1222)))) (q (q (ReplayFast.packedGroup 6 0x72c54985f7005219dc337863f00a203ba014c043006a000400b8a9100922c241be8831000a020412080bb195600a2028c2110bae128a024c043006a000400b8831000a020412080bb195632cc5d280298f8200a2021c617152100d64db8a908053014c5118808804f2a4400080090c2629e44db8476803700045548016800b000400b8241017632ac00f8a65027a0c4c43e879d106201345d9818b123a049c4a781d110ce2194434813b05d22a4449d8a1b0f81000600080bb107e00144ed85bf0b822a42001c1191526173c27b811c80032a4412080bb000a0c64185832b066624444fe80a7036a003c0008005017602942af835d064a27f44188bc50c2e0142000ca93076e02841bc800106ce20c40138071152602841bc8367162a27f44188001076e06f40da83b307722f440398029003601bc5a482170a0207d41e280030cda237c36c40298f3a071446a83f914ae0fac02e85e8804f009c00d806f066a085c01a81f509d6035401488df0a05009e58a883112221e740e288d507f2295c2f4891d0bda1dfc436400f8c5e184c5ca4005856e0ae40078aab155e001401383191522089c15d80bb13a62374182891100862f1452a809d17c5010e26889b70f3a274c54983b703961c74391872711c62f941888895050614044058171134a05f40ac4005856e0ae40078aaf055a0aec00289d30086105c2af8a9301e60eda021c78d008614dc15b82b9001e2abc18c8a91044e02ec024879d057624441768bb5123a165c3454049860a091459d4043856e0ae40078aab11ba2a42002c00f056e0ae40028aab11ba2a42002c2b70572003c5578a91044e0aec4ed8005041e01bc3b4862906220124021847109fa29544484049856e0ae40078a91155626dc11380bb06e201241228c0c800b0adc15c800f15562a4411380bb00fa001415b82b9001e2abc11382ad05762a443b4804308e2276c5498b7501e501f61b88049048a26dc6064049863202ec02440438f9e187a002c043056e0ae40078aaf1556276c18c8a91044e06d405d807d0ca6290438e87230e4e1c541228be502fa10040fb80050296006c01a407d856e0ae40078aab13b60c6454880bb06e22904122804980920c12037ca93085a043a021c2b70572003c5488aab008609144ed8a4080870c6415b82b9001e2abc548822715560aec05d804306e201bc48889db00fa0fa40a389b700fe276c3a889e30c5223ac188834480ff2d240bb85010bf2255401e8311068901f615b82b9001e2abc55580bb15220c64021837100de276c488822705760654577872b1526295c3a889e3064101be113830514f20bf2021c00f056e0ae4548822715562abc15682bb0176073c0e58a93009213ac18c89b7008501464ed89e30c52096a024c2b70572003c5578a9103962a4c0e78227057624444ed89e30c52295447a4043860a276c4f186290086046c043831c8087230c46089a2801f2a4405d8b8903a22e54315800f067a2a4c0e782bb13b6052c4f1862903ee0c4427b8a551121003e00780bb1712074419e8b9504122a4c542823707ba1c7a007c2b9047a0c7c05d8b89172a0c6401980e508860c12004c9d3001e316c021801f009a1fbc3fc879d00120aec024804b1521012644487d680872a4400780090576005c3ce890d187e22245498493116208840e489d1002e26344ce814915f62a7a020c3111121003e00482bb0086005c4c6800f133a264c4cc807d002e0f34548820503b60aec15b8007129e010400b835d15220f3415d8493116208840a640419526295427f875f008201bc3a2839b0e7a06b42908ab1039e18c439280cd165101061888890801f005c021898d00120ae415d82b7008226744cc8017003e013454881db066208141ae89d3001e2a4c5ba8c2f00922a4c21681cf08b61d5405f81ad00a20452024c3d109b20c440bf84f50092139c1a288e9096e0f9c487841f08c21ffc0f3896680fb1e7400b8a91079a0d74486814d187e0fec2538a930d52253c40284930f5901be54884970442239454785d70d1e16641b9848680b3028c1c840558eb617dc32f8bdc80a304fc3ba400f83b629542fb875b0ebe040413f84b709b223a413540098082005c00f800f00a200241ae8429131a2c541fc8947185e2a4441a899d1326081402a8a4b08520f6c488879d0daa258c3554055809a0bcc1968453152605bc1f981cf12321ef418d817e8013003c0288017003e01640078051011a022c03f807d0086005c122811307a6002400c80bf0a4202f40d686d30a0e2a443a28b150f9608844be84f50b8a0c24488806f0daa0fe2004c00f00a201f403f80170116044c4c9898d133a002402a80430082091465581a7152205241fd89d70fae04140fb890d10321fb42e180fb0512289c2034059809a0bcc5498c570fe9003e02a8043002e007c1228059002e0ecc02a8043008209141e18849001e263c1ae836713262ac46558085011e005c12283b3078626644c9898d133a21241ae828d0e8a296c5488149000e11d45498a550ebe1e744ae89610bea25c44b6842301ba0f942e6817e811f205c0d48bbd1526147433f88bb123d021602a80430082021400b804300aa26ac3308041131a26743a28cb30252193404784f50899023e00b899d131a32cc4c98161022e2a444ce8a8d12f902160d480c7010a) (q (ReplayFast.packedGroup 6 0xfa002c01f0006013400b8a91136e185c002835d0016006c00a800100062a444db86170016006c00b800506ba007c02683cb0de20024566800709e6090427a8125046200742cc82090bae0084393800d002204bc1678039047e15f402d895108d1008600b835d063e011c07d864d152615f448889510f8500765e082a9052d005600a812d025e0c7c07d8b1512f900563e0861708b601240108a9280170004290800b052e2432005c01700062a444db8005003202fc005800703ee1e5400a801700062a444db8005003202fc005801f009a012409689d4802b2a4c52a8adc80172a4430b80af00b20f446598a93039e1d144ea812d035900160018a910c2e000400489c9136e005c00389d309e609040028019017e148405e850700160a5c486400b802a02bc2d6804b07a2125c6598b81039e1d142f981ad03e604b426f82190fba0c7c0768222800b2a444db800300122b3430b8001002e007c02680070482006c00282ad062621f409b80c100ad001600080170006007c0268007152226dc30b801b1d4630b407c8cad193600244e489d30d1a090401189450b5604942728e411c2e001400f8ce1101a2a1c60c8959088e15bc00582d70cf60a6c22886891c0207b42638017039e1d543ad82b5118a0cfc6908a9319ee05ec18f8267046636bc07d852f096a2b44067801c800b001428c803a804700244e484f3002e090418884d70f82180c09c81f305e2137c5b782a909dd00767478e1f05c60b4406d401b83ae2a4200ac84f002e135c0fb8a570f1a05e445b400780ee2a42002c647073e173a001c0170006001415c801d000a0ae405e80170482006c18188f3000e000c07d8207002a004c093802301e22a4c0418b38803b0cd464b401b802e049c28f80070006001415c80fb017a0054009824100120004655803106ba006c4868a551406120434f85b91419006e5498b3901962a42003c0170036001c548401b800a005c00a8013024e10ac5498c3e800b000c00b81270482007400280fb00362a4400388fb004a005c00d8a91000e001400e80bf07ee19341158a92804b141c5be8079162a103c20480250a42009c00b824103a6017c0894027835a1d14034822116c217144be40258462027a00dc003000a03ec00e8017024e0904004879d121a27441e7815d0966006c05f8a91048600bc1cd8cab136e309c1328263072e009426f84e5075e03843e0835d0271006e3ce8009121a27440ae80050006005c45b890d0f3a30fc1f58a9309ea2b1a002c00500122cea002c2b7002e049c1778a91040a00142908ab10412006c00b812705de081400382bb0002295427f8101008208843a287430e7a06b40e7853d032e03a4071890f0ffe084c5d0401b952622c448680e1044209e2002c017024e0bbc54889b7040a001c15d8005073611d45498a5509fe010411085190036166200ec01d05fe20c400b8127083a2a4c6288474803b237c00b81270a3e000c00480351522009c00180fb1062237c4828017024e105443e8b7d017e2a441cd8151136e0072013c081000603ec00b81270a3e000400389b70322009c05f8507162a02b41108745005100d63ce803106ba0d9c1b48ab115220e6c5e082210f8200d443e89d112c900d600b81270a3e00041cd82211062237c4828035000603ec1024035804e03dc0318a9280631e7441888df120a213c1fc8b1513a2020452b815d10121f042f68966805322c40b381ac804f20c446f839b08ea088454985b902fd00760c88982803708940274005801213ca001c003106a1072001c9d10012006c0018a930009006e25883ce800b005c54888b1024e0bbc2498a4b048200245118835044225f403a85c5126e25ea001c3f515260724525879d10c614042da86a905090006013801b003a1f044e882a50002007c001804d000a0adc15c82ad0576009c22a801b003a1f043ce8a91136e18844e88ae9029200c200ec001003e000c026800508aa1e7400b82b705722aac05d8a910736009c15d82ad0482002427288a1008a030c5498ca3122210c41a2850102120444598812b0e4e2a0200dc001000a007c001804d08aa053a001c001002e001415b82b9155602ec548839b004e0aec1568009026600d40d3801b0542000c0618043009202ec0008005002e0adc15c8aab004e00d40d38a91054204cc15d82ad00522d1c01e89d30815000e1978a9107360ab400b8241152629542fb875100060072024c35d06620512021ca9109e617cc2f68251062213bc26f81f30c2a1924233403d95221e344db84170b1d00763e0801c806b0004099832f002e001415b82b9155602ec548839b004e0ab412081cf03a2072c5498a550bee000c3e0801c80532a444db89d3162619b200eca5509aa100400e40279522000400b8005056e0ae4555800909e6007c05d839b004e0134099877f034e0b1405c81cf152622ac26f84fd01d6040c1f840278002005c00282b705722aac05d839b0012090422a8007004e328c488862101bd009e000800508aa0024279809b0e4e2cc2002c0bb0002001400b802710b2193400f804d024e253c0e88a91118a2a443ce8911003e013400b82411956002427989e10542187c4018651136e1dfc548803d0dee0c442eb82f10af607ca013c001001213cc00b80bb004e2e3c5488035008601244628b09039e) (ReplayFast.packedGroup 5 0x18f4062889d0035002600180010166001452f8371039e20fc0078019001226dc2db8c388013091411b80c9001100563448d21000601c46708001185a20340548a5f05a615bc2d38261005611440078e01000a02cc41f84a1049223747208b35136e3034122801913a6163418881b50f5e32b457b867b06e2073c70b891305c6141400e83110d120c6c4778cab0a9a15745d182bb08b2260c27f8a4b0029007661c801b85762024277841709d615842b1808902ad002662389db121a2aec33985530aba00242df8a408033000c059883f06e2073c0008497132a19dc2a58a8e802b195407e400f801e0054378883c802b000c0598bfd000a000c0388a5f13a60004007851f036a01cc059883f06e2073c4cf825f119e232c21c8aa114ae05944bf83951525003e0018315055a02cc52f883f06e2073c00088e714da0c1c1228911089a276c25884f50afd002e50c88f90e262a3a002c005000602cc0008007132a14745ca8a5f044e0f4454840059522000c05980070009002615d8339110213ba003c1cf0eaa0dc2002c005000e0024001800f0166002c00a8b370e5a24441c3800301660adc15c8aab17120aec33289c50ce619e45ce8983082e28c45158a510f1a284c58f80e70065005600380050012002c001800f002a227431e40159062237c27785610ac626dc1c9400b800a000c03881b5019a17742eb81f706221f5c3c1800b11be20c4587835880170c440fb80010cca000c03881b50166002c0dd803f082e1e340698a7b02ae0d9c182850709d603445558911005e21e40868b8880170aec1788cab060612ac0698855082e154c4384009800602cc28e851f172a04b40978720800f001400085ab09ea127c22780030a9a030c15d8b36800b000c03884bb019a0ab40da8073062a02cc000866510fa00b4519851f08da1f0400280c50f2a0fb44af8af910620e9a002c9c503ee17b42ff40039522002c05e85210032001441a8a23002e000400389950442000c0e787630e9e1d143a18787035a2aac0ff82010ee616a449d4003801602fc00b80bd0a0e148400c8005106a292c00f8003009a090400089950442073c3b1874f0e8a1d0c0d6812d15560c7c10d821d12be16a42424007800e007c0008003009a002c05f8017017a141c2908005106a288c00484f30482028c2d584f509ca228414b849f122204dc5108bad0f0e0c2415b831f155608240d28a91139226dc0f9818d14122b32005c005106a288c52580170482000400580b7014616ac27a84e51142127c383806080172a4400484f300060004003800b0c5e184422d8064801717241e84007800a20d45258003000e))) (q (q (ReplayFast.packedGroup 4 0x26dc5484007864e30345d882b70f1e0612000c001136e2a42000c0010006001400480b3000e20fc486800b15260034298801d068a228444e800f13a606d405980110f1e1364548400f93a606d4579860502421364548400d8002000c059890d0632001441f800700120034009820700ce0ae4320894b0646140429a85570a62168c00780030166004c4a5800d06462082007c1f301b22d3c327800f006e2de431f400f836a035a005c001000602cc486883f001206d427f8531002a105c209800b001e081c03382b90c8205ac5488a83136e2924238400f800220fc004890d09fe14c400e85230031002e00180150826105420b8009000202cc48684ff0a62001441f8007001e13fc29882071522002c4198470801f0074010400b952213fc298847100361df42d9893b001611fc43a8189001e1c9c4d0400b9522228418889c5001500865428018803b000c15d883105e230e4104823c803726dc2ee893f14922c5c0b4401580120004001890d061a20fc2af8b030576006400a8a84803313fc29889d314aa01541a385d2802b13fc03888370a5a1a9c14e8b3f03061e02007ca1910de041c0fb40099522003c00180b300e220fc1b881cf036a26dc00c8c9b002a3a3c00482bb003615342b28567089e0e4c31e89331739006e15d883f0186) (ReplayFast.packedGroup 3 0x400b8005024e27840018a91044e2a540518be512aa2a340e78143118a14840058017000a049c5488227151a27845f281cf01762312005c90d0b5a002403587dd00f500165488001055600140058a91000a125c05780ab00020aac25385ad001a148429e8bd70e65003600284a700020aac54a8a91121a02bc0558b5f18160cec55a80030b36012c3f7871880170e8c16280bb0a1a2a4a002c90d00160c44000879d0009002e000896f066e1e742f689d112cd002604b80990b3212b404a88ab00d61852003c9dd153100160368a988007007c0264001800213ec006800300162a4c0598319000a20fc00481b5000e)) (q (ReplayFast.packedGroup 1 0xaaa002cb5f07a2163400340038016000400b8005024e27840018a91044e2d7c54a83370f3a2434246800900d6163448a87c109e603fc61489f28017) (ReplayFast.packedGroup 0 0x1c5488003016606d457881a90356089c0e789e1121a000400240078002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a400a0800000008000a000000004000000084020000824100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a400a0800000008000a000000004000000084020000824100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a400a0800000008000a000000004000000084020000824100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 59, 77, 86, 91, 122, 157, 159, 175, 207, 213, 215, 226, 229, 231, 235] 0x8a400a0800000008000a000000004000000084020000824100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
