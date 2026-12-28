import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16c6d129c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2d84f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x118a2f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2544681d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3646b897)) (.fork (leaf 0x14624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f460881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1857032aa)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10a163) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1021842f851) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac718cb)) (.fork (leaf 0x14227c4b81f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1422744d895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844e821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16625449883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2cc53837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2781f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x4e01c)) (.fork (leaf 0x1822c456891) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d81b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d232463889)) (.fork (leaf 0x108a0f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xd619c31823) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422644a889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1181c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be344678cb)) (.fork (leaf 0xf61cc31833) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x1822e45a899)) (.fork (leaf 0xbe16c2781f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x5)) (.fork (leaf 0x1e22c457891) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1a433847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c63847)) (.fork (leaf 0x10116f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xba1540e815)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1021842c821) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e639c718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc39867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca31461845)) (.fork (leaf 0xe21bc2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4748b1)) (.fork (leaf 0x16629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1518f2)) (leaf 0x3703e05c8b61682a04c038)) (.fork (leaf 0x10915f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5b036)) (.fork (leaf 0x16e2d459893) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2c45788f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x120890))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744c821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc53837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12689c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x15222414809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61b43582b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744681d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69897)) (.fork (leaf 0x20220430841) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56891) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3446788f)) (.fork (leaf 0xe618c29833) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1722d41c835)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2781f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18628c41803) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15687c)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1a433863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635469893)) (.fork (leaf 0x1021e434839) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844f89d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842e859) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d639c718a3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x103175) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc598a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x10f1bd)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422744d81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d636c678cb)) (.fork (leaf 0xea1cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2dc53897) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x10115f) (leaf 0x20238440861))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0x124898))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19631461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x5602c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33847) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437851) (leaf 0xc8589310))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844e899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1548f8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b45288d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235464859)) (.fork (leaf 0x19e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61b435863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f879) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc568a9) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10e195) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21b43584d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c63897)) (.fork (leaf 0x15226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1a433847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12781e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a232463889)) (.fork (leaf 0x10616f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4c821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xea1541a815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1538f6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1722644b889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xde1ac3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x110a1f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1101b9)) (.fork (leaf 0x10c15f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15229c52889) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x72064)) (.fork (leaf 0x1762d4598a3) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x2b9)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439853) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1422741081d)) (.fork (leaf 0x16e2cc53897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1558fa)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d452895) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3646b897)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61cc31833) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x20230440841)) (.fork (leaf 0x1722dc5a899) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16ced229c)) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d81f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e32c6384f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x123816))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045f8b9)) (.fork (leaf 0x1d61ec35863) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744a81d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x18624c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc54831) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x185703604)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xde1a433863) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a839) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2f45688d) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc4581300))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xda1341680d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842f821) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678c9)) (.fork (leaf 0x102175) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be2844f88f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1422744d88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021f43685d) (leaf 0x128820))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13625c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2dc59837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43582d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x4f01e)) (.fork (leaf 0x1622b448831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x10a16f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227c48821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x154878)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c31843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722644a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x15e2444788b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2844e895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043f87d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de344678cb)) (.fork (leaf 0x1e61ec39863) (leaf 0x122814))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x720dc1a833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1822e45a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x202384688a1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19224444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x85)) (.fork (leaf 0x1622bc48831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x10416f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13a2540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x153876)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722c454889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59833) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a433829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1cc31853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a626c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x10e1b9)) (.fork (leaf 0x10aa13) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d439835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14227c4d897) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea15422815) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b7)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde19c23827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d234464889)) (.fork (leaf 0xee1d439863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15587a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c61cc35863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x131832))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2744681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0x13224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xea15429845) (leaf 0x20238460881)) (.fork (leaf 0x1822c457831) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1568fc)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde1a433827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae33c63847)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x11f80e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b634c6585b)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d639c71863)) (.fork (leaf 0x10d197) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0x108175) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2344580d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc59893) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0x121892))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4748d1)) (.fork (leaf 0x16629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a625c49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xde19c17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x10815f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b43584d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19623445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5a034)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2b3)) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc33827) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622bc5382f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0x1021c428831) (leaf 0x120810))) (.fork (.fork (leaf 0x104147) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722844c889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1322240c809)) (.fork (leaf 0x1722d459835) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61ec3686b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x20220438841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c4578ad) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b43582d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19226444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215422815) (leaf 0x87)) (.fork (leaf 0x1622b454831) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xde19c31827) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12789e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b232463889)) (.fork (leaf 0x10716f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844f891) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc598a7) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17def42a6)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e234467851)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde1ac3382f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b859)) (.fork (leaf 0x11718d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x104151) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xced96242))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842f85d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d42a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c634c61883)) (.fork (leaf 0xe21bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2bb)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea35469895)) (.fork (leaf 0x104a07) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63cc758db)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227448821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(start h 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x184f022aa)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x105163) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da394628a5)) (.fork (leaf 0x13e2744d893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f470881)) (.fork (leaf 0x1822c4578a9) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xba15426845)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d241d4c7770ef62eaa1d2c91f185224721d0d03303ce40d21cfcc1307b90e7638c87ea8737314c41e426d944209b213bc8c904ed0e563a38b94833b06740de4347868e2e6a1c8c1e70a910bbe3818b9c813b02743118b9885d30bbc17481b485e70bec179438f895e12c43b4438d8e2a1da21c4c1c90dea1bb21c3c99918b6265a1c1c8eb159a24521bcc69317210dc6216835b8a6614021acc535168e2e621a1c9a106850d5e1f783d706ab0df41bf81b4868f06444b88343934a06f219fc69717210bce17981b486732e6429983378136092a19ac771188e1daa197c123024a06ea196cbf90f990cae49a8939036d0c6e5cc825517d209420c8cb9b12da06444b8430586ea0dc40da42e785ea099a172c37b06f206d2171c34b06a206ea170d05520c908a61148e9a85bf08a474c42dd84523a5a16dc2291d290b661148e92820b04146d842d3820a36ba164c1051b590b1e0828daa858304146d4420b8416368a15ec20b1b410ad61058d9e8567082c6ce42b18416366a108c2111b090abe1088d82855b08446c042a9842235fa153c2111af90a960058d748547090c68e42a18486346a14dc2431a310a4e1218d168523088c67d422f845e33aa142c22f19d108ee11d8cdc848b08ec66d4217999a091410b8cbe84f7091465d4277971a0b4a139cb89058109be4568b9c84db2cdc135c8c514d1099e1f383d684cb1dc4614876e84c71c3c3b742498eea1bec3a6423d80da06d2114ce8f00023a42112c321005a0ca2110cb950e9a308c3a5421399e633d4047c607011e2e6a108cd79039235ea105cd970e363662103cd8717c63622082cda503a2369a081cd651ac634dc5ee8d388017002c6af8d4e8017092408182431a3e08fc688823d1a0208bc6788105041608441098221040e002c83190611901002e0058c8e840f081c64e4221844a329a109c221196908461098cc48417082c66a41058452338a081c243047e088c117823b1a6634d46908d231a3a34346878d0319fa33ac66e8103042e084465e8cbf197232b40828caa82073334663810317250926121823f044635246a58d371a72091c6978d1d1a1e33ec6798bcb19e9091e69c8d371a422f5c6914245848a32a40e18caa848b084465642439a26073c68a423f844608f467f4223847e090c11182170422333c6688cc9197a32fc65c8cad020232aa121c23b19bd08fe1178cec847b08f411d822919c108f61178cee8477335c0018cd8845f33940e28ce68453082c1118cd28417084c1058cc2842708841098cb2844308941108ca4844b0894114906120be31fa114c00b191908961038c9a8447082c10b8cc08417084c1058cb0842708841098ca284430884111905f20ba31f2111c00b191508861038c98842f082c1088cae8417084c1058ca08427084c10b905d20b631ea10bc00b1911084e1038c968423082c64f82110426416482b8c768427002c6424211840e324a105c20b0422416c82c8c788423002c643420b992a081e5c68c9080172e2464140098012308400542058012307c00541e78012307400541e58012306c00541e380123054005400780122ff40054005800a2eec00341d1800a2ee400341cf800a2edc0034003800a2ed4003400180022ecc00141c980022ec400141c580022ebc00141c380022eb400141bd971e2e2c5d341bb971a2e245d241b797162e3c5d141b597122e345d041a596f6002a0d1cb77001506865b7800a833f2b8c005419d91ba001a0cbc8db000d065646c80068327235c003419191aa001a0bfc8d1000d05f6466800682f71cb400341798e56001a0bbc725000d05d6391800682bb1c7c00341578dd6000a0a9c6e9000505463738002829f1b94001414d8c76001a0a5c639000d052631b8006828f18c400341458c5e001a0a1c62d000d05063158006827f18a4003413d8bda000a09dc5e5000504e62f18002826f1784001412f8bb2001a08fc5d7000d04762ea80068237174c00341178ba2001a08ac5cf000d044e2e680068223172c003410d8b92001a084c5c7000d041e2cb8002820b165400141018b26000a07ec0070b22001207dc0070b1e001207ac0070b1a0012070c0070b16001206fc0070b12001206ec0070b0e001206dc0030b0a000206cc0030b06000206bc0030b02000206ac0030afe0002069c0030afa0002068c0030af60002067c0090af2002a066c56d0011032e2b58008817b15a400440b38a820022058c4d5001102be2148008815b109c00440ab88460022054c4210011029e20f8008814b0b8c00240a385c20012050c2df0009027e16c8004812f0ad4000409385660002048c2b1000102361568000810b0a94004407f82fa001203bc17b000901ce0bb800480e305d4002406f82a60002036c151000101ae0a7800080d30534000406782960002032c1490001018e059800480c302c4002405f815e001202ec0ad000901460548004809f029c002404d81460012025c073000101260388000807701ac002402f80d20012016c065000900ae0178000805300b4000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x91413d851c8b2716ac0218b908a6b3df41f88f7a88e7097423944299346267c2148342890b14d4242407380e62e62237c1c5013611ba0aac1c9031a05b40aa45918002238446088a08acb07142fa85ee80eb071403d8074881f15942078b928acb26ec1ed441587de1052276cb950ef213b22a7c1c5016e026c03a445b972a2aec381874c8893014c2e2844887fb07241fe44479732059c22d444594ee29e422384448a1327bc4fd846b07b9015e029805715aa1da2211cb910c92108a124c24917290dc61b88b9e840b2e443488c2d067d06b61f682050922153c2b241ab972a06ac5f081ac8a0b2e7c2848c130a0902d60e780b48b1f14245cf45018a022e7a285c50b173d16363f98b988b171fc45cc45898fda2e622c3c007112116163a78b9487470e8c5cd4583800222820f2c1e515d916065238b9c83cf079c5a7457f800a237a2bec2050ac915ee3478b908af31a445c84577839e18f22bac973173515ce4b78b9a856f000415b457192e22e6a2b7c1e3141915b60e48154874f0e9c5cd456b838a01d2077c0ef1721039e0738b9081d303a45c840ed81da2e422b4c1c3006106060e8818089b3079426c41b183622e522b3c1ab1729069e0d38b948ac706b45ca41af835e2e522b0c1c90dd9093e1278b9884a309445cc424d849a2e62155c0070555094e1298b988aa329245ce454994962e722a3c74b172915163a68b948a871d1c5ca4541949a2e7229ecb05173d140e5218b9c823304645c942ad8a062e7a14dc1c50bdd0026004857084770ab414d8d6d1ade35946b181030a7a0a6c6b681031ade353c6a98d3d047634843288d228a7b2e440958d4d1aa634f411d8d210186348a14dc29b1a9d107e7a8841f1ea506a60d48b948a77031c06281b48a732e44424860306f114b66f2877d1bcd098e3ba82628a3b1474665429b8536355a253c4a72051149e25390268427084c67b44fb89f6341a01dc03f00760c8a1a9ceff06a63c02292ce39100238ea291cf51134e3d4a290c32101420c8a28fc78b03da06f41dec00503750d6e73a88791ce50bbe7238e491c7238ec7168bfb1c490a963f58b9885430f545ea83de81cb2e440738bd301c90a461948bbf0649091e0b8886f1731090e1ed8c0507a908fe4d1899f1755088e49b893b04230d6c5cf40eb972203bc5df80ea84172e6412c8252840f12dc0c3848a82c30ef45cf41058e321da2079c1c30b3d03260b082ef1729002e103851f020a082c1178d9504220a84148800b044608fc1218d751aee091c0798d231a4235946b18cf319ea03243308b9081e733ec68782a51a42358c68180f317250a9668e8d0b1a3634c46a28d4f1ab50a461488d2b054a040c6a042a1854a040c1508d451aba002c6bb451f9b6636f2103cdd11b9e147c6df82071b81147e1178d91057a0b4c157cdb31b7508be157851f0536357411782a11a8d147e6b9829b1aae353a14dc22f1a863504123823b842e349a117c217052234b210bc29b0a3e1484117823b0a3a085a290c21319f1147e27d8d088a3b331c2e28cc88a373a040038e828a333aec0028ebc8a273b2417c8eca8a1f2e4c7c5840f1f1914362868b9d1ff62b0c7fe450d972a3fec24e8ffc894f2e7481284a72045141e8228205208d0a8e8268009209d0a861488d31054613ec11f8d0c85230a8428382130521141e27d8d0a842733cc1098b91011633d227fcead118e3aba125c24b173113f65cc871910de1fca13fce3904fe38ea27dcd03013a341227bcd631aca1b7c36c81bc89eb3be47868f0f1dfe3c047798c0d1dd513ce2d2868e89df06f40e781ba89db16a43a744e9924613a220acb9107e20f9c20a837889d324a40de44e795762aba272c3ef09bd138638d809d0fce092a1c6c38d036d137e47288eb07ad136e3b584d1025e06f226bcb9d1492315452544d592d62e6a0f7c1ef175113463b4815d0ed5133e1b583610375132e5cc816b08b5095612a8b988993129c5ce44c58a0e2e7a25cca19143606da258c7491729129e58b851b173d11ce12c825b04be06ec1ae84731751125e0f881f30369124e2468491175112265d4829704b20942242c8c51335120e1f783f108f31a545c8403d865e06ec01e80f088ef05c41254473891a0d7c194446f83e601d2236c8e311d206da235c0bb172511a621c84370369119e5cd897118aa25ca232c96d173511765228b9c833b266c0ce899088b7096c129407384960944039845384ba06ea226c08901cd112656d8768888f1b6c36e8baa888b29f453c8a7714f606f436a86d7175510ee7ef8a7f1fc110ae4da89b9037910a63c28baa884f08cc5e38236884b1b843718baa884717e434744218e2a06da20fc9b1135a06f220eca81150a2eaa20bca25144606da20ac5ff173510466f58e00881738e41308e3a880f25d45cd4405933630d44cc440194da316453843fd8dee1bb21f9c71514d10fa680681e5201d0f8e37b81b6833b05140ce43d39fbe3f845438a89037904860908b9287a32c1462943cf87b2303c1ea409d813a2e4a1e5cf231e710f267cc81e31f350f0681783c0878f0d0c4ca43c5982214221e1c7f517310e861d0903887830e8481b43bf94f229dc5d543bd8a162fd428043b9972a1d240bb8746876f1bf40de43b38a2e07d428343af8f3a1bb21d6c5170a0d0e765a0839c8757)) (q (ReplayFast.packedGroup 6 0x10c109469d9dbe3bca34dcde50f1e379a0f0cde503c2379a2c5c58b17311a663878a7102f61dba34bcfc11fa51a5615782a28cf7041438c867a8d2737943c58de68d23383c70b468f97321c343b7817907851a365cc870d0b1a05e43b7468b828606f2343ce39100a38ea215cf5108563d4a342c91918ae246a341cde50f06379a2c5c617132e05342c5467f933605144c8467d8e322b3c082867b82221dba33bc7f90ced18865cc87fb0c4119de3ff8baa8ceb3d247af44db81c2037408984da8ce710245c9466f9d3a0afc74f405980b2019a168c2d1056d19b645c899b032a247a335c6390686265a31ccc350c2e18e2331c3eb07ad19862a181170a89197e55b8abd1755197656781048cb73f1432ccfd71fcd195e20482a08cab2314566891e8ca716fc2de83a10a4e0abc1e082a28c971ff40de464787b630241eb46459c2e38b2320c64118ae190e2dd8ad5123519062dd8ad5123118fe2fd829a8c7b051430b8485173118ee3fe86170b1518e61a181bd1172266a31bcb990e1a1fec2c646358a2e0ab2250c4a1091518ce5cd81bd068618042ba4631823e046c2bc462f925e24ac5d5462d908e20f2060c0bf018206d215fc26f057e2e6a315cadd096e2452314c49500820c82313c24f17ca0942312c0bf018216aa311c0f3036d1886388858c8c3f2b7425689148c372c4c5cf84c903ea131230cc189036918565c884450b7216a41024613922a24640be84da8c1f1cd439d845c892f06d424b86068c1b056c305c16f0ad918265c880bf0b59181e0ad81830ad9181637f81bc8bef15240c9845c8b23284c2c845f5836a125c0aa45b994f629f40de408f811e2e422c8c8a70b2111365c88287089916de15d82b680cf00d406081850ad1019603380650a010ece1d98b9e8b6314042d7c1ff03fa06d22d6cb91050e01ec07345ab886a10cc0da41a7834e2fac0d441dd83b207740dd45a7972a0a1c0ad81a88b4700dc0c78568860f0c1c18481b48b3f22fc2c1459d9f7a3f5216dcfad1f020b6a2cdcf571ed516667968f408b2f3c1478d45959db63bba289cedb1de90d6e1ad85128abf38fc729455d9c7e396229fc4891c51147e7098e288a3b384c71742e985d23802153c2a71bb9146e6e28ddc8a330a9c6eb450f9b8a375a286c4ff0b723f4227fc50d09fe16dc7d7450d8a1e3efa27fc4ff05b616c47c144ff89fe16bc7b644ff89fe16b47ac44ff89fe16ac7a144ff89fe169c79744ff85b2168c78e42d98566146c78342b3850a1464778428589fe0a1415982d91d4913fe27f8edc850b141c142859f1cd5141e277859d1ca913be253859b1c81129e24485991c55122624485971c29122617485951c0510fe5fa85151732144424442e9858214746f642c1854e0b046ec42a785620a9c6e34031801e00340e1805505d200c2209c9fb08250dae1b5892712620d84277441b8f0607a428f43af942a072438a86f9075d106620d841886df14fc21f42d78abe0dba161c55f05ad0af62ae82c2842f085c15e4245842e354c122850d1ad50ac610b82b10a0e35521f4c3e9094d16fe2df84a68bdf3f747f645ed9fba3faa2f5cfdb1fd517a67da8fca8bcf3ed47e445e59eee0b7a2f1cf4d1ec917867a78f628bbf3d347b145dd9e463cea2edcf251e71176677d8f108baf3bf478845d59dfa3c4a2e9c2c91dcd08a672f82288ba3398411445cf9c6e392a2e6ce351c95172e71b8e4c8b93382470f45c79c163882005c00b1bf10b4e0058df6857b354c1584217857a085c69442bd9a4a34fa151d03b05450abe81d9040845f08bc6f0427b845e377a005c22f0016378a11dc27b1b9108be2e382af05a60af411d822f1b25171e13d8dcc8b8709ec6e542a3a07e0a8a1d0d0310741129e80f84a68a4f406c29343e99ff20fa22dfcff707d113ee7fa84fa8b7b3fcc27d45b99f76143e2db8faa85bf3e2416f42dd9f0e0b721e4cf850792143c7c943c987923e822dbc5b10b6e3dfc2878f8e8b6f0f247ce45b19ed216be7aa85ad9e7e16ae79585a79e32168e781851b9dda146627f8ed885933aac16442c79d520b1a15acea70569144e75182b289ff0b6428985191d4213fc75845198a323afa289c5131d9908a67388228855339bc15442939cda0a4a1adce6905090b662cf82d90a36399c1ad8e768a37146c742459f9ca2167671e859b9c4e166670885979bfe16566f4851d9baa0b061538dc2856335a412242a78a1a147416082b11b16359c153451d9b6636d2286cd510a0f349469d42139972084a170ccb704250a8e17082a30a0e412a151c2a320a50b86170850d0a0e4122286c2a320a10fa61f4900b0a1a400a1f4c3e9202913ee27d90090a1a400227dc3e920250b7e16f850f1f2d0b7e1e48fa485bb0b742878f9485bb0f247d142db85b6143c7c842db87923e7a164c2c905b613fc75c42db8a323b1a164c5131da90b1e16382c909fe3ada164c5191d890b1e2898ed2856b0ad416384ff1d690b1e28c8ec2856b144c76842b385660ad427f8eb2856b146476042b38a263b3a114c22905660d6c73f42b38a363a32154c2df05520d6c73e42a98a363a2a149c2dd05260d6c73d42938a363a22142c2db050a0d6c73c42858a363a1a13dc27b059208ec6c782b484f736cc6dc4245848a0b1c15982a91b1909166d98db684270a4c27d8213050a) (q (ReplayFast.packedGroup 6 0x379c5f88dd28f13155c331c3730cc5140e2818c6b08b91e1653e8b9b0b7208c62ff8346810b08c40428232886307c421886d685970b2c15b4781972a211c35d477f97220fe402080e483bf077c0ed8ba88ee717e414d40b59322318c4c9405d93f627bc1ef4051939a0be41eb404d80a2017402680b48ee337bc296875a8ecf3cd47f38f491fae3d7c16e87028eb7370428d8b951bde37c40f087579ba6143a3aaca651f99173e1f8857089430bac2e7448f891e1282173c95305cd1d4e5ca87750dfa15123a4c719159e29a23a3c04501e51cee45585188e470d0c0de88bd133519be23687088bcb0fb45d445cf87ce0f7a2e5cf0906a6159a2bcc5cf0b9638e471d8e311c4a2fec71141478af2051c2bd439b873615645cf455589922c4c38e42df8bca155215ac2df0aa90a4e14982b484f709ec6f945e9845e37d22aac5550bd10b262aa8fc6858f0b1c33782c91dd119461638ee4851f0b1c771428b85162e5414788611721160606f85808c1b12e43a44583802a1d1a06cc0d90b05035e06b87228b47036439d442f8306183217dc2fb0b450bfe17f842e81b7036c328473180a61cc2329c927099e24c4329460b8862182a2c8c93d0b2109ce15f82728a37170c28d46b58d6a2e623a7c0b117511d3623482b68cdb2e7c49b8b370cd910be21786a485bb3dcc16e474b959e13422c0c58117391d260db87130f2e1cfa3a3c5ab0d491d0e2c983208b0316e437f85808e832e542d286ba8e7f1be42b0473d82fe06f239dc0d5126a230c2c14739869a0ca239bc7790ed91cd632881b68e4b1c945ce46ad8b4203ca1f0c40907c1194606b80d30f2e1ab2061c0c30ca22e422f3c5e50bcd1cce76b8ede8e6302e40c2803486cb0d941b48ba88dc30b04371841103c2374a1dac3b50a462e6a026c04d009e08d2313cf5b07931b847b783c8825b008400c8b9908a602643134063825a2e4a02fc6271731017602e806304690146028805f04691cbe5c88379184611e2122c77904891cb63d387a5036d1cae0bd81bc876b3d441da8f528e5335946b1812d17250da677f83691e01160e25c88a70b050d9678083651dfd1c9e1898efe8b373bfc6068f0085b7166c16d4383918a0e0a0d8cb9503622f0c0d7412b82561b645c8426b959a09aa392c70115761172391c32b0c7d029605281ba8e432e6471185250e3f38b472142b1972234e4158465b8aaa196a34fcfd70d3d114e12d84528e3b2e7c29981f50a090e761ce8b9885df39241778e231c591c262e087078b4a03ca10bc2170d0e06f2382c15b036502de05b80b9036900ee290803b03751c0e2aa8fc48df717fc0de460b831a182a076c08b01d91bbe3778b9c8deb29cc6238a6c811f2124301857a8117022c04746ed972a125437646ef8b0231042a046ed808206a2375c8c30b05093e5cc8253179e093a374c15b050e08c2360c8bd1329159e7758f0b1dae16520f6c04109320c820f4cde51bce07a40f681ba80ef06a403b856682cb08c403f82348253049c0948ba882b305640b2856c8d772e543808abb0a850ac608182b10d5e353235cc87910de094a355c51707451a7e7f385bd0a4d194e0e881bc8a6b02ec5c88651107914665cd86ab0ae50b865ce82e11fb217bc360865285d31ae46e98b910d3e34e428c84110d620ba2286c2e10ca5084e29a86bb042619bc35c850c8bcb14d42f242db8d7614d416d44ff8d721aec29a82130cde13fc7ea43c98a6a0f222e1c6b90b850d6e337835a850b1ae43378213050a3bd215ac66f056913be35c821309de3962163c66f058d174e33785d284f71ae413d423b8d7208ea153c2130d720a9a117c6b9045d0ace35c866f04260aca29fc6b9042614fa253c6b90426129a16cc2130d7219bc16c8f1a8dcf084c35c85188a0f1ae410985068dcb084c35c84ef1ca51b8e35c821305d10b0635c821305810ac635c82130561040e35c82130205122635c8213091238ba2e4c00b0b91171e00585c68b7f0b842df43e985c20fa227dc2e109f516f617085bc8bd31aec2f445e78d76179a16ec53505b90b7e29a8f7905bd1b8635d8fb08aab1aec7d945378c9219340db429d8a6e12ac206829d0aaa002236bc1710ad91b560b982528da7391c20546cf956a2ae45d544ed972a13b42d487790d9d1b460de85b9117629ba336cb130cd916165ca85850d9f310425846cd9dfe0dac78046cb90f221bc5cc81f506351b2671c827d1c751b1e17882f703691b1630b89948d872b5426d86428d8310ec7f3434f84261ae4160852d08210d361a6834f175103a65c880e9178e03b235fc08304ba08e2226cb9100820fe422646b58b12312c15242d38ab22d845cf400b8d720b4c35f8dd30d7a1ad400546bf84f6002a35ec1e11b7d1aee7d38a271f511ae66c380c91b110b8656a900484271ae4109859305c11ae65ca82e1008a084a35bc3fb17211ad611d822e8d6712b424546b18a5a37020cac70d0f061dba0bec17d032a2662357cd650256358a0bfc17f14e11ab60db84170e2e0e2231dc63b173100d601a856884df2e6c137860308c91aae61684068d5312bc24546a7918a29d2352c2cf056d0fee1fd89e517351a8e01c856882ff05fc53446a18eea1c34132466d942214f2122c775037905164c8866d133605140de42179c72200c71d4103842e040c122469f85c2) (ReplayFast.packedGroup 6 0x11f423d81f70c6a11fc42e8b9f01862e742388adf032211942b888a7029611f423d81f70c6a15c40c8847f10ba2e742388481141e076c413414b8352056c29d83550a020adc4638455141e052c40f86e11129225e3d5844516b5036644d80d511c622fc06c47ed968209aa370c89d08f2042408b876a82971eac2bd814b022a06f42dc870f14dd06a623e847b03ee11fc42e80c308e2120456f87ed0dc20a2c427881f0352226c507889d11291b86061847108fe217424087ed03ee11ec23e8adf0af620fc08a832107760fb444c82810dc216943968b9906e2283c44b489d821a04743b5489b83ee11ec240847d0fe22e643d387a50e5a11b441d47f1973e0dc436b83548e8b0d540b041db81861eac2bd814b173a20fc08a81db037a16e43a287f08f0b23141ac878514e5076e19081ab07da076c44ccb9f06420eec15685010a2202f40564635973e0dcc31a4895973e225c1b98894912f2e7c1568517112b064443886fa90d71df40d947ab840a20fc43583788e9f123c25987ab0e9d011e0198046910b22140db41af819206ba1b6c65306d9224e49381bc90b3231442c4891918a2d0420b874890b31f2c5a08749154a1efc20b4643823e190a41dc5c10e8d20e67a282dd1eb61c0c1e48fd71f823f9c7e983e91fc60e8427d86950a4f149c1e0474f8bca0ca2056c321064a02b43a74819816217945d480a907b11eae259834c8ddb2c9c5ce46e183521bb441d45db8f5620e2158c81905610dde1bb88590bb517be42c85ee8bd31eac40c86e084530ddc42c822885c3216417042e990321eac174434f8f5620641a7450d90b21432109c7ab10320ddc2f4821289ff0ddc3d588190bd213fa2cbc3770b2d0a163d588190bd20a12277c8190f5613ba2eec3770bb90f2e1bb83ca854f206415342b390321eac159453f90321eac29f44a790321eac25346e790321b9a283c8190f56141a372c8190f561b92371c8190f561b8a160c8190581040e40c810288231eac20844898f56206424445c98f561722005c7ab0016382471043a190b20e821e0c8590781223e1bb8f1e911b1eac703488b8f563812444c3771e41221e46080d890e721cc1944885882e1c5c534468580720c8419283bb06d61a8c2e2868491070d0c20248819682283c4628a7290ff1c4c02b4047808e15a2285cb9f0a162fdc156487d968602d243dcb9308120f52210c4210ffd21d61eb8bd907bd21ce1fd883a90e31c3c53e87fe90db00c41aa47398bca1ce2325c7fb0c95046604c811890d70fec190486596821d22018c039018e00c2431c0390fa9218629d83d490bf0cec498864290bb0fbc31442d98f560ddc40c82b30b2e216c16c41578816388a0a8c15102ae1172316c80d0c5915767228e0f0a3d09d613a8ba8814b157414940618192182a017c061005e029242dc59b1dd521668158b4320590dde78a83771e2a24ec78b437797360ddc78b45c78f56381c2e346739c660bba13ec0c30ce60f3a13cc27d04f206ea3d5cdfb03ee37f2369cb991c4a38c436941f78f5607dc5cc4853807e0c8a408c0d30b822082150cb9b05420f7c5c883f110211f8e7ad87e290a30fbc415484d8a762e4a425c7031fad18665ce8a7b0a81062e0c586189087157c1ad483f8b2601145ca483b808a15ea377cb9d14f61bba41cc8190a5a2e540f487290dc109a671c82691c7520de707840b1c2e1c7a35fc2870d7d20d61ee8c0b07b520ce20480bb07b120ae20480bb07b9209640c8b931a9e1abc160482188da1a1240ec38107a9136626c8ba89037114c12a4807900e206669080c31a45205e70c8e2d0f85204e1478ef69023180c26a480f87d602ec1ed480d8f3a1e7c0db480b973613546328572900f040c6a7480598c22aba400cacf141e2aba1d2c36b07491ffe5378c5b14e11fd60c6818f06a91fce0c5818906a91fc637e84d68fdf2e7c216871c8fdb11e41bc872f008a0a2c0d445e587ca17923f5ceff099e3c023f3c2931c86395a3f2ceff0ca63c02034c06904951f8e1e48fc08fbf2e5403b8159007206d219ec33d06760c923b3c5130b950aa638c8a7480ab171402a891a852717a414942298bd215e471982291c8e174c72d85d905520f2c14785df1dee179c78685eb1e421d9c286435b8bd20d6a3edc5e9055117462f485d08fb317a411442b38bd20aca16cc5e905b117be7e682c91fae0b842f78fc10a1a3ee421d8fe68faf0dcc1f384de8fab031c02985688cb70d6413545db9dbe3be427a85d51e42176c79a85df1e92179c7af85eb05ba196c28647d394361cfa348ce4705de149434847378b761cda3e8c3590a6629aa3e5cb410c3a02d2347cb990d1e30d434647c9973221bc39681b70e260f0a3c9cde50f26379a3e3c8b9134210123e2ceff12623c023e1ce4308151cae330872b0a8904fe4d2813f133115f628a857c8f83239c3dfc5c112291ef65348c6b14d51eee3ca886f187a18b23dcc5bb1262245a3dac5bb0ef21daa37dc6fb173508c63ba8b9b0ef208c412247b38b4a06da3d8c00503791ebe04180f08e470d0c3918617070d1bee37d83468e772e6c4d0873a8f5b097c12c8ba88f531c6c12945658c2215920b5cb9904b605ac12747a389b619023cdc7170ac1127624e8b9d0f1f2aec5ca45e99cca0a2c731422f8bd208bc3c68dda845f08bc6f9478d9bca)))) (q (q (ReplayFast.packedGroup 6 0x2f4295865b0e3606a41aa8b990d4600e42e28321064a1dac1f283ed016220643d68281052e07ac12a80f7055512ce5ce8a0f070200940fb847b08e211fc2408adf10ba08c41aa81a90e361da43ff826b0b7616e459e88990bfe27844f183bf108a225a118c73b0d4600e42e283210ed60fec11888990f1606aa0edc38103ee314424781c30b821da40ed8354891f1e943d3846d0e5a12e40c8448389562e7c06c813b004a11f423d81f708e211fc2408adf0fde14cc28a851102a61a8c01c80ad04b20f345c980570fc207dc1a08b92879b0a042e288790d961ae45c980f70e360aac0f5876c86831a8c01c8057015a1c6c14b820a82a72e7c1aa815b0fe104f61fd89db07b1036609d802508fa2e7c0fb8b9d08f611fc56f850101b204f423e847f068104f60a9813d08fa11ec0fb8501017a2e7c15685110a2a11c423f848115be0dc45cc87a518a211b419585c10e1220ec1e6876a82a7283c0a940d98276009423e847b03ee18d45ce847f15be036423d847d03ee0ab4264847f15be0dc45cc87a50f4e2d9439d846d07ae0fec11c87a70f4a11b4628872d0b821ab40f14153827a2314499835904d60f540a989fb08da1efc19543cd835607ac056434192660f542048b928473229c50c859e83c7134437d4191914e167a09dc83108fa11ec0fb8025173e2e740c88381027614020c8c47d08f600945ce847108fe12043548adf032211f423d81f70c6a00945cf847108fe12043548b9d15be2e4c06c8863110d06465cc87a50f4e11b440f81c303ee18d45078b9f168209ac38d860706aa036209dc13d070211c423d847f090211f43548a0f15be2d94462883906b20f541eb8a690bfe27ec0a980b508da0cac0a0862b0202120a06cc8c516ca07dc5cf83d507ae0ab428089fb07f613241ac8785027602d2012cb611726031c1a08b9f06aa07e4012838101b22e7423d848108fa2b7c507819110e212cc23f8471173a030c5c980bb004a2b7c507848108f6031c1a08b9f06aa07e40d4871b08fa06443ff82391c1e353c08185c31ba6376c3b8888b1c2e34dc4388a7b09ee1b9c450851d1c9e08bc2e3888d1c3a15e43ec86731cb61f6c1638fcd0876148c1b98f271e7a40641e68f671f6e102c247847f08e22e7406180d9172602ec0128adf141e120423d80c706822e7c1aa81f903521c6c23e81910ffe08e4438815b07020dcc1dd81e3099209042c78281051214ac3a7448f9c863bac72b826b05262d043288e251dee147c2ea855f0796123a259cb9910de2d0433d8723073a26343a4448f86b6177c37085e70bd508e630188490f562d6c5a9844483c712cc23d848108fa11fc2478b9d14f229dc2388adf04720a2c1408289107a2d6c5a98869088a2eac3d581e301161eb45d48511046508e653c8a7714f615f45ad8b53088a1a2c41188690f562eac04581e30f5a08e2345c83d0ed21dbc42281111756278437d40259726031c1a08b9f06aa07e4012424189922c9c2c78241046d00961a08b9f077611ec238847f090211f4354889516822e64443802506410d065b0889f1ba611f423d816108b23f3480c8b9f173a10ec50780c31f6e11fc2408adf1e7a148c4388359118a09ac5b2874914e61c6c7b38b991c4a29ec0fa840b09ee2e4c31a80c50176031c43a8f271c9e34dc1fd88070b8608bc6ed85c7111a1dc42e6888b0fb238743698e5b0fb60b1c0d481b5056e0d047758d4f0dce2d6c5a984450a72383c41b8e570526194477b85d50796177c2f385eb114a1b820bfc68d09fa05fc34582a4914b0d6c2af851f1143104435885e8913f11f423d816108b22e7c5ce8a0f01b22b7c1ac88c504d629cc3b18761172614d442a8845154e2d6c1df89e90c55226e07080fb08011b867758ee109ea3bcc44485671e6a1b8230ccb9d1156186244cc8710f071cec37d46ad8b661ab20a5c7830f1606f206cc0d918a504de0ad843081b3120423d81f7173e11f406c84c90b1e2e74156837d0296283c1ac826b0e3604dc5c94895973a283c1dd847b08e211fc135871b0c0e0d5401283208297115c5c98137835214ea06ccb9d08fa120423f847b173e03641c08137029607dc23d847d173e0e0428080c315be17fc41c414b88fa11ec0fb8b9d090211fc5cf80d9070204dc0a585009073283c09e893506b223141358a7302a616e4195846d0e89052e50780c308e211fc56f8359118a29cc5c980bb16b62d4c41384450f5504de0fb889481b311f423d81f7029618d45ce8b9f10721cec56f813701b2283c4388c2d0df60eec238847f06420ca4012835503922314236885e84f338e413c8e3a90732e740a5813701b211f423d81f70c6a30b40618adf107103665cf81f701862e7423d847108fe120423e889506fa0eec5c980c70a76056c06c8320912b14045c9845708aa031406382b7035206d2443c37d06fe0d540ad85f490732e7c0fb87850a01207e443872c8f0b283c3c2835904d6054c23685a3036e1d162da86ad8d5a06da200c5b914e6100445d871103791b867a4888f1ebe3cc441c41db8e3606a60ad856c83232e7c22c819102c2056c1aa4191973e117c22c856d0e89052e23f885d173e07dc0618b9d08f611c4240847d15be2e4c5ec80c702960fec4ed89e113c60c841ef835502b615b438d80d9141e1ffc44b8845077e2cf4135414b818e) (q (ReplayFast.packedGroup 6 0x2e645538aa309662e721cac47d02a22d843248025172a1934427847b0c6a2e7455d84b908ae13b43c18aa70cd20e540d644b3835a1c4c1fe43958dee0e52258c6f70a6d0eae5ca89e10cd20eaa0a8cb6102a111e604c81ba88af2e5455d87528893027405a4151804a2e544278150880727ec09e43999176249c48b431781a219ba0a8cb9f02a207dc0fa883d10de2e620a8c31702a22e7450787190fd90de64d286c482a30c5c23e847b16ca18d45cf8025172a11fc5c98b9d15761d4c2768379070224d41118939055a13241cc895d0806286c3898150873321d41fd834309aa22ac0de83ef0c2e10542bd81490b4a1f221bcc025172a11f4238847b173a13b455d875306860c5c5c984ab093e2d9431a8b9f08fe120404283fb0e86150c06486f706f2132428c88a7015a0e621bcc58f06b2115c335856d06f105460a883fc880724e4337832a815b1e9c0564085972a2e7c55d875309da0d0c233808b0c0617fc0de87c70e7627ec4f489f709922c6c590858f055a14a422b837d089215b4042840288930ea422d44038a7617941ec431788fa11ec5cf8b99062e0e041118501004a24d45ca8939173e2e74507865b0e2a0e6218bc317004a2e645ca847d08f618d45cf847108fe12043f78b9d09922aec3a984ed0e760d0c0de86fb0a320fec4538743072a032437b86d70fe20de40e181b70c220e1a1ccc46d08910c5e012847d08f618d456f8479004a11f423d863508e211fc5ce8b9507f61d0c56f8abb0ea613b450785850a861ddc3bd86f70962231418b834313c627841cc861113ee100a258c46d0b46112223cc4790bfe11945ce4479804a11f423d863515be08845ce4465972a2aec3a984ed141e06f445e831688931c240db4403932a0f365978baa84432e5455d84ed04410e661a18317070b18441c3437987f627ec02e813d1726031c1aa4317973e06f42dc873b062e29ca110ca0f08ce0d0c0aecb9514fa1bf43ff815d04410d165ca87790b5212c21a0c3850732142a18bc3590992163a152cc49113509661ac8a72832b374c25940b3822a0de2012c02516c1015620183e507b100965ce848108fe009402a8b9f01662a9c3268649097206b40e4835517261c54351882f0891036623288a70a6d02ce56f847d08fe2e74012805504b208c418b80d908f6058422a82b708fa11fc3278b9f08f605841ac8adf10de065434783d513f6192432684b9046202cc55382a5154e2e4c437847f09021a8c2e280570c3e1c4c45f8536854b06b40e48713036a0a943b481fb013a185c2dd82ad0c6a15ac1a181bd099222ac04584d4835b19340d68536862f096402a847b08e211fc240847d0d522b7c5ce8231941e19343248b410fda231438b82311109096602a8b9d08f611f45cc8195973e06540b0423188da06b61958190832b192432684b90a66196c38a853708da168a059c3fb13b60f5a053c7130fa501565ce805504b22e740128b9f01b2029c02a886f17260e0405680b3070211fc24081f906aa2a9c55181c3032206b2059c59f062e213c25784ad07020df41bf8025173a11ec238847f09022b7c0ca847b0902072411880b2832b0d5401c86a30356015c0ca871308da00e435186850b8a057c3ef886b0ed50c5e437883c84b3283c120c8c510c908c62368238835b1a8c0a9c87f036d02ce0e481a9036e1c6c2e0838e815b18743b9405580aa208c02a8855173e11f40128481109e0a2c56f80ad173a03640538a0f10e22e6405981f507020dcc23d847108fe054c5cf81f5046200e435184c906420c940d585c50b1e06b41f280b10ed602f429581eb1751054e1aa81a904821c6c39d87ff04d629dc53c8b3d0d1501565ce8025173e029c0a98b9310d22d4c5ad8aa715be02b45078871173207d41c0837308f611c423f848110ba096446286a300720154190832507f624c43178b1b113109661aa81a90e36196c3ff850514f629dc22283bf099208fc10289e113d215bc08d86fa82a7036441e40ad804a2e7c0538b99016607d423d847108fe120423e84ab0fde054c28a851117262e6429981f515be0d0401c86a3015a14cc0fa8259079902ce23d847f090207543518886814f02cc0128345173e2e7423d847f08fa2b7c0b081f517320c5c012847d01662e7c06c81f5173221bc2cf8bf508f605841a28b9d0a5206b40534317968a283c5b2826b118a0f5438b89fb0f9602d423686170caa24540898400816718ac23d847d055a1404059802501b20d145cf8b9d0a2a029a0d7c3170355029e5cc847f08fa2b7c5b283d513f6216405e8b9906b211fc23e8b6507aa27ec1eb80a710de167c1fd847109022b7c257849f0d1e2ea423c84e514361c543b7876903d6170419583fd035e1582272c939065611b42e0870910761dac0f581aa88f312bc5cc847d15be19ac2c585bb113a0e3c3b586130e26045c272846d0bf211e2315c47b08fa0ab428084c9004a0d145cf8b9d08fe0dc45b283d507ae27ec1fd8399141e196c4628adf0e2a2a9c48a85bb0b820cac44c434588fe11f41a28b6507a909060ad82410351167e145883c81b3036441844b38dce2282241c3430bfe119a0edc64f10f504ee32687a50656123a07bc9330cd503664168adf173e0364240847b173a04ec012847d03b62e642418a0f16ca07dc31a847108fe2e4c25984c90b1e) (ReplayFast.packedGroup 6 0x4541f8833b080d04565c8808f0a7204543a4442185d60dcc1f388750941054623381510bf210822bfc3430b7215fc0de46438c86190408d833e8e932c9c44c470b800a114a133c37304cd1626451857489df2c9c39d424789de0a4a047c08f172105fe56f824702fd0e3e3ca870a82ff2e64437867d0cba1d2438c8b41172205fc1c787a50e5a185c2ff8537020216244138149067d1e2e79e8f488807100c1ec478994ee0efc11f89e108cd1b065a0864b06861b023c2cfcd173a3edc21d81588ef726942ba4777882214723bac51f095a104229fc53f0abe102a250c2eb06e60f9c25084038806101a3b9c3730941054651981508ee3283c5ce47499682230c51187488aff22f4455857e8d6b1c6435a47678eb6222a3a7cf0b111d1d0e4f085388cd33b7c334473d8dc2390a1eec3e707b91ce66a781028e431b1c351469f81620c7a2edc49d155d04c66b281311ac50f061e483c105921a7a09acf090b961b341ad86830bb504ce09981348e17212441e46f18ee606da0bfcb9910de1c640bf46e18a4a389236bca0f10091b2e2ed835a8d8b29ec45d8a728c0b181426b46b981fa038407d86d08d5b0b247eb46a1924e0d8434cc35b0d1712b42edc5070abd10063cb84008b3f34dc6e0859f082200142ed46858d061b32329cdc1172a19ac329835b01ea03ec2af84f70bd2147a329cdc1172a19ac784835b1dfe3c042af86530a3e1ca42f4466f9dfe3c043e288928cd73b5c3b340b3816615ea2cdc7870b0d159e447859b0acd19a6779857c8cbf11fc2058e428cb31324282462f83a206ea14acb99052a082a2a6cb9100820fbc2a683888c57396c3ed46098b5605822a6c6090d8d0a262a683ed0511187e2d5871c871301041c446139bde222a2f2c693042d167e69b8b911b822e5420885e90d0613da2c5c15b0dad106e20d8de68afb3c24447435d86ba1eb22b4c50f08210fde0fc81fb03690c361fb8406849b2fcc126430b83ba06c211acb951dfe1b34185830d03b2158a119c23317c208d2286ce4f0a1915762088e188a8f1794203450d88f60dda283c4110a3d139623f8e4308221b240f444d38b2a1f942cb44c39e12223c79844b384f2001410b44ad9bca379c0f481cf029511fe70c847e89030a4c70c8e5708ff388c3908e2d0ab911f67a2862688f7395c149447388223864716407980f215aa01fc03f06a20c9209ac135175111c6175873885130a242be440786522f0c19343d38a0e0d6a1c7c6990e79091e5078b9c82b317ac38186590a19054651a840680ff21bc350402d804a2e4423f802d10ba2e52016cb6509662e4c0a88025172211c423f829108f6120423e885d07120fbc05d8593005a0f641e989fb02b221e4434887710de091c5cc853303fa1b5c35c824b019201fc04e8099037600141c389a51346267c122865f0a8d056623e847f08e200945c884b3172605442578adf0f6a056454b83ef01760f644fd83d305220e24016859310ba12ac1468b9d09860d0c239840512021c641c74159804a054423f8b9110ba11f423884b3172602ec1e983ef07b227ec14883890b2612b423d8481173a07e40ac8abb09860dac32a447383f22e64299817108e6093a261c7750dfa151a259cb9f16c1119616d8fc288031c5c39f415182a22d9217dc05301720bea14bc73106a90a0e378870b0ac1054614b84b708fe00945c8847102a211f456f8283118a0fbc1488b4117260de405d83d307b207245ce89fb141e10043e5893108da247a141cb9903ea054414b828287ff2cbc5394283804a2e4425a84a3037e07345c9847d08e20a341f7847f017612cc02a828317310ac601b8568851b0a341ff857c852f2d940128151172211c423f847d05620a5c0fe8b9301760f4e1c4803706ad0ac60128b9117322e4c05d83ef09650a5e0128b9108fe21745ca852d1b7e009415885c3045e171c4468dd31bb61dc44458e1d0af2393c3ec8b9108ca1abc6a782e91c3219cc72d87db058e054423f84c30f123c9c2918f3d1ece3f3469c847b08e211f456f8ed705220e241f78055051e02c42c983d9106612cc4fd80cd1dd638944628ef7102e14fc3dc85d51cae0f2c14985df1dbe13d44448f351e923d7c16e82b5052e26944d189a1133e0d0c1e9824504c6102c38785eb10d221dc2af826d0cbe0d6c80c85470dc21bf47dc4297918a0e1c242899b013a2cdc2c7843e85071eb4127852b02522ea414b8283055511962618025172211c423f847d15be1192261c025172202ec5c944b388fe11f456f83d9106627ec42c446585220fbc1ec8403819a02c419980a90986104c20c84d2879f14ac1d5c5110b1d0e562ca859687130fbc19042219156293a0a8cb9f16c104ee1ec83cf0b9d021638a8388804b2d845cf8151004a2e5423d847d0c9a1924042838106560584110853317322e7438a813b09721bdc2b0422196c22e7c23e815108f602141c0816106b219341958649082e1c541354085804a2e540a88b61173e02140fb81f517322a9c55184b3173902161ca84c908fa11fc0a880c316c22e7c3278b93004a2e54240884f08f618d42c780bd06b2088424f8b9d0aaa115c2768b990cd6100c042422196c211f40a8847b072a18d40128b95109e2b7c5ce8b951576119458d8b210bfe08841d58b5a872b05445b08b9f004a2e541ca81f703ea))) (q (ReplayFast.packedGroup 6 0xf02054c407016208940588b9903ea23140e681d31f9a148c5ca8adf1fde126c7db855906ba27ec06680a90f721eb41b74225844a0a24169837713f603343dc80e106dd0dde7db835c86df0d0c242825286bb3d9c1ef83731e7a3c9c28641358d2a0b4a08ac87111c623a45c88b65118a0be41d78135101a11b45c984070ab20d7443a825906e61ee408a89f713c6128218ac03f172a0be419d8407120e12a426081cd03a60f941f68241173223140fa87ad04a609541ac844884632e645a0886f0d69013e125804f04a506be18a81ae82ff0fc41cf813c827321dc3b084450ffd04d61f883e7022900fe201803f141e2e7201fcb9d02fe0f7417c8d4f02061d6c4458dd31b82143c01f8b650ab20fbc79e8b9500822b7c557849d063e23141bb882f0d8609047128b991dd6393c7b38b6120323b5c291823b045e22342e38fef10e204d456f8871087605fc1208e25173223141bb8e4f105e20a441880c3007e2d941f78b61203215645ad8b950082374c76b8fcd0a46370411d822f111a171c1d78b271726353c118810305f23cf43ad850f155e1b0c2d1888b093a0d0c70e86d3063e15e42e88e5b04b2174c3ed80fb0c020a3c1b78139132a0e1c59789fb13d21b3c121880906e61f3451f8572826b383c2058e1b0b9a38c43ec8e470ba6396c3ed828f1dee175412c80fb106e04d2201cb9f16c10f761bb80c3007e2d941f78559172a2b7c118840286ef0ddc5078b9c86ef00fc5b283ef16c240642ac8b950082374c76b8dc1047608bc44685c715be05fc5c988c50176393c11882f9155e12746a7831f0206217c3ad850f111638742bc87d90ba609043698e5b0fb60a3c79e8b9d1dd63bdc2ea82411c4a2e647b38ed71f9a148c7f7887104b203ec1bb80fb0b4610ec4628523075e0dbc3cf835c86ef383c41b840b026b395c1498edf09ea3bcc44481350bba223c2ef8f371e923d7c16e82b50f090dbe7b38ed71fde06dc2e08811122a0d844fd84ad048610441b988171e4e395c1498fb706ed0d76308863e84b3224c2bf423196ca00fc05d817f118a0fbc2ac8b61172a2b7c1c4805503da101c43a83d9093a126c263837d13f603345578b9d099a1ee4438836f068610144cd899917322d0c04e823103ea10fc3d684270b1e056c21e4231973a0ebc593846d0c3218440de417f807e0fbc5ca82eb0676101a01fc17f007e283c5ce417f973e2d820a8c873064900fe76b8dc1047608bc2e3888d100e1d6c4458e1d0af2393c3ec85d302fe374c2878b9115be00fc6a7859f1c3219cc72d87db051e2d842ac883120322e7411882f9155e06b438a81510ffd08c621d864f1ece030c76b8fcd0a463fbc13382311e7a3c9c71288171cae0a4c7db83768453390c0524151946e158202ec37307b900fe01f8b9c808b1cf440b403f82fe2b7c01f8b61203215645ad8b5316ca3d9c775843b1dae370411d822f0b8e2234403875b111638742bc8e4f0fb2174c6e9850f1f9a148c5ca8fef081601745c88b651ece23144388e4f1b8208ec117888d100e1d6c4458e1d1ba6143c29185c7172a2c9c5c98d4f0b3e386412c83f102a22e44462825913c20fc4424860303ea2d945ca837312c618d41d9887506b2121417c82f114e6103c557853b088a0efc24e806d067e21a4022853503561edc2cd41519e4e12845578ab502a2102c0fa90191dd621c421d8ed71f9a3fbc51a8fb711020d7412d86cd0451054628c834309de08fa02ece0f1c2e19cc72d87db051e3bdc2ea815108422e444f083f1185a07d44628871172a0dcc4b1863507660d6424286c5172629cc4ca840f00ba11141df80c505f221a442286c7155e1b0c19f806d093a06f402281ab0286166a210cf271a9e167c28e8e431cae0a4c7db8f3d06ed0546205855916c22e445b28f671dd621c476b85231fde05442ac8b61118a2e445b2887106e60f9c1d98359172629cc43a82f9155e28d451984210d86172c32041519e4e0f2c3a483430c62119c55785a30bfe12740a881bd0afe20ec4938325180a0c7a3a4d0190d261f142088f0d0a3a22247218f351cae17841498edf1de63c244478f310d173d2c3e4463190e20d0c23385ff0bf21b4438a846c8b97208c31844ef90d21b0a114cf3d0451128627783af1092180c462887105f2238c474846d080e203431f8611107a06f443487b90f12263c5394259972214e408a844506e609641d941358b9604d41ad80230d1510861a185b90bfe25da1aec8c50ffe29cc38d8b43049e2e4a070c35d08a5022e69b8b910ca6353a01fcb9505d600fc1f8833b080d00fe56f88711fde3704291817f1c9e2d945b08559172a108479388070eb6222c2508e0f03ea102c70b8ed7047608bc4468e1d0ce6396c3ed828f0b8e15e43ec85d306a6175c1e580e106860bac5c8803f1e4e3b5c11d822f0b8e15e43ec85d30ce6396c3ed828f16c240642ac8f6715be10ec6e988070a1e3f342918fef093a2abc7db87490d26104428e8e431cae0a4c79e8376807f2264233803f0992022c2ff81bd000a114c11940e19ba634dc403850f17223b5c070869309ee104428e8e431cae0a4c76f84f511123cd42f0878b111e19ac1ad855f094e353a3c5d0191ece1e2c79887c99ebe0b7415a85ef0f8f0f243dfcf5b0f573cf47a2474990e20d0c23385ff11ee15fa250c42105d6) (q (ReplayFast.packedGroup 6 0x17341d08ef70baa0f2c2ef85e7100e146c6e9850f081e383c41b847b1dbe13d4779843d1e923d7c16e870303423cc42be874f1dfe3c0436684cf0d061ca46a782b286672f9c0588496833b3cf477b85d50796177c2f38edf09ea3bcc21e8f491ebe0b7438181a11e6215f47808a0f0e322d04462865d0d4e23e453e819c85c3103c34881e284eb21bc05680a7071e11b411c853683c7388c70b81e31c5a036210bc5bb09b61da4389882083c73bac76b862b051e3bdc2ea83cb0bbe179c23d8edf09ea3bcc21e8f491ebe0b7438182e11f820f247ad8f451e6215f43a78eff1e021f142ca892706c2085c34c40d98cbe13947218411000a1792067cb931b8208ec117800b100e146c00384bf1ba6143c2078e1d0af215645ca8b6508a22d84175833d16c2406420487731e4e3d9c1758353094a12ec5c88ed70a463fbc4378e4f07420364061838f1c1e0a241a68e171e7a3edc06781eb1c660bbc13a84110c561774147847b0bae3b7c1e584f50bbe10f42f38f491ebe0b7438182e11f820f247ad8f451e6215f428988430676147c2038e230776084206cce4f08121dcc7b382eb00aa090c19983d91e7a0fb406c8e0f015a12fc43790191e4e0d4c25284bb1dae148c56f8fef069a09d47db81eb0822386471982ef0c560a3c2eb83cb0bbe179c2ee847b1dbe13d421e8f491ebe0b7438182e11f820f247ad8f451e6215f428988430a3e388c2aa873b080a143411c802706aa07240db85c10942078a202c031080a0d5219ecb9904220cf41dd833b080d0cf620482eb00aa0f641f68b990a66129425d87ad08be093a013cadf0386009c25c85db06791436236890b0a1903664378b270c06029c06c838e8adf16e4353429781760a5c1eb454780820fbc0734455856e11540b043ab8a520eaa1b1c4e90add0d36175828906c60d342a345ef968223143de45dd9c1e385c28e865e8ba73d2c7af41eb9bca07ac6f345d1973214cc0fa871d043e093a2e5ce0f094e210c0ab81348b8f2e6405881b50b0707fc2c1456f8dba15ba2cdc5170e39165e5c880bb050e03a40738129041e0d8a186c0e1061a1eb21b1c5290a221412070c7ad06c603822c5cb990a7605c4127458397320a6419c458197321f0a2afc34308cd14fe07a80dd0df502b632480ac84eb38e471d827f04e9106e20d8de48a1b1c4c3b444cd8812131e1aa824286670fc409e8333080d068680c82e103423f02260c37d0d4912a60de83430aed128632680d10e8905fe4ed817e850728943ce8282858f1744163449b8fb20b1a23fc5d10ba50e863ec85d2855f0e84157447191121772232c8891e6d10f64448f3484f709ec446422f845e2232210ce5d0fb5103e6f8888a83b7030c0ed440583e2162a0c8c93503210f3e1e78b9e862f034c18b427d8c9e09f2201c0d110211006299865a87bb03d42c040d781a2035a1e0c0110b050e7e513843c86ef2854200428989360a22053c797014d0dbe3d28a150e2e0ff2022c04508fd0d6e29f835a86bb170418ac86f0cb90a4e05886c706ad09b61b9880e84ab2e643d3861d10de0e72112c07b0a9d07561b983eb0c8d074e05d8b92829f1ffc0a784d6800f001c5078b9c800f001c5cf8b6081630bdc0584081810211ba0e6c1fd03fe1b1a0e3cb950306169a04ac61d0c7d01e604a8078835f2eac4fb891683431efc1e4419f8ffe29cc5a184e082a340643454139830a060c0da41358dca0d6a08cc25104aa1c6c32d411585d60fbc4288c13106502c60c28862815305445c8408b88ca3f4a033c855108a0efa031cb9300c6046201fc6ff0659001e01f8b9515be071c0ea81bf000e01045b28559050e06ac0d8849d02b62abc17c806706ae02ec5c94007807e3b5c2918dc1047608bc44685c7172a2b7c7f78b911a6e201c3ad888b1c3a15e40458aaf03422d845b28b5b0ab240647b382411732389436985d10ba6001c7758d4f01522e745c88603011600fc56f8aaf034212740df81c70b460ebc5c8853710922e540d5883f10760cfc4068139107902a670788370816397472787db1e7a395c14782931dee3b7c2ea84f51de6194c444888f0bba3cdc2ef8f491ebe0b7415a8784800f09045cc88c5093a07340e98adf098212a4175833b080e0fb41f281f50f5a094c12a83590a5602745398471132a067c003823e811734dc403875b11162e4401f81d30a4637045ca8adf062a3bac5b288e31ece022c29b8d4f173a1c54136901904822e6432d8ed7047608bc2e3888d1c3a15e436985d10ba638947f78871075e1ae4707883709ee07d420584471cba17a472786cd0fb6147c79e8e570bb20a3c2af82931dee0d6c76f8f0d0cd61654444888f0b2e177479b8f330bbe3d247a28f5f1eb60b741e482b50bde0b4a045cb9d1dae370411d822f0b8e2234403875b111638742bc831504821b4c2e885d31c4a2e645b288c505f200fc0e681d31f9a148c5ca8adf1fde10ec4388115106e07d472e87db051e2d8480c80a9062a2d8480c8ed71b8208ec11785c7111a201c3ad888b1c3a15e412086d30ba2174c5cc8e2515be2e5401f8115106e39743ed828f1dd63bdc2ea8e0f081610ec5b28f67037e071c7e685231fde0f9c0d78f271dfe0f2c78688891e6a393c79e85e11e92395c7af829305ba3b7c15a8ef3011617ac44785bf1e620e847a281351eb6) (ReplayFast.packedGroup 6 0x113a252c3bf14e912665cc8533092f05cc1254491973214cc36a44679c2e117e38f847a88ab1254103428d89220a32050c51b0a5a184a04fc09f01420d22228c40910c106360c681b4889f03041ab444d8ab22d845cf4253964e1be439f860310921c6c19682528843390c2104443893a1dc455744339c2e383c437838e884b037c37f81ec8323283c0c84117822e0812202cb911a7220921f6cf0d08e10f8642185250b95036628780d887871a1c364841a877700941078b9087230fbc43a43898a6e0e3a1a6c0dd085503667078e231732103c32280d8866717fc2544305860a0cca17ec2fd09810c364cb8c571329049e5cc886f0f2a049a177c2fb06ad0b8605286e1048d0ace05d83e0855f194477b400380060d0a0ffc1ff0a9d049e5cc870d0ff6049a152c3af036d0a8e61a83c284eb2cdc1ac833c84bf14ec1f0422b8bfe1dea09bcd65084a358a016c189026d001e0168006820b04140db421f83fa0dc2082c5c110de041210bc8a70dd5083e17a885c83db1e5432587cc83c7132458982ac83430abc151419b8e3217ba0ccc53b006213320c8c2a50d7105f63ca886f107904a676b857d0e9e3bfc78086a10b29049e1e18c350c6d03fe30086170aed039631a8c17067900be60b82ac800f001c5c9402794320642003c02f01ca15640038b61005e2e5401380b1077503965cc81f4817b040c6a74027805e009c5b08b6515be15646e0823b045e002c5ca8dd31bb603940fb80bb07de02b40fd81f9069a02f2072c8070a1e103c70e857907de045402085231fde078c066c287041e039205ec6c707ad00be2ac8b65004e2e540038217000e114476b8129005e001c2ac8b65004e04547758b611ece148c7f78dc1047608bc69c88070a36374c287840f1c3a1b4c5ca8b991c9e18ac14785330a0a38941f78041050e102c0b580e51f6e08b4159402f8252009c05d8b9500820fbc0d08b6116ca001c2ac8287051216b410b80e901ca05f4093821d045608b405e8c17089e110c21a85ab0d8e153420383d9019a03fc1c88035005e06640c040bd8b1e02f42cb417d9b8208ec117800b0252201c28d8dd30a1e103c70e85790ab22d9401383ef1e7a045405d8b6120323d9c5ca80411dae148c0038fef1c1e0a1c14485ad089a03a470b8fb71e4e049c71982ef08fe07b421a85ab0d8e15341eb83d9019a138c07f80351c9e066c0be82e083db04a401380bb172a0fbc02080e9024e001c5b0828910de15645b2811515be0eac06682f90f4609d20d0c4990d3d05f612f8236819b101c1ec80cd103104a60038b950ab22b7c01381a102fa2e645b08129086a05c42e84129800e2e542ac8adf004e06840be8b6516c22e6429980bb07de0a24094844f049e087c262837f0d8e07b41ec80cd061905f65b2821702f906862ac8b65004e3cf408a8b611ece2e5476b852315be001c7f78dc11f6e085c6e9817d17323894299816b08a204a4727815b0d7e1fac299833d1e4e102c11d822f1c1e386c7188e470c560a3c005857908fe3bac77b85d50796177c2f38ddb1e1a10f47a48f5f05ba1c0c0d08f310afa3bcc76f847b106e353c20782ab8206143a094cb990a660a2414380bb07de0eac108871d06fe0d54363838903da101c02a83d9019a0c34094843f10322f3c08582ab033200d210bc217086a10ba10bc0b1050e02ec1f78041052e0d541f6417d815a2d9408a8b6110de085c0be81c9086a11b431a82390a6e06dc2e084d10c460d0c344840482fb02b41438b6507de045405d8041086602b4437821716ca20c43d2848f08da03540e185c108060d5426887690c460f6c3ee87cf0d0219e44fd817d095110ce1a683ed07ad1016340846687db0f6c363807b00ea03e4078434d822a21bc10b83ef01760dfc1aa86c703860e241ec84b9093a27ec557846d0e2615843b486f31202220a13aca0f0e322d0446286a706f216e2067cf0d0879009e0678027173207d2013cb61019e001c2ac8b95004e0eec0588b92804f2e4c6e0823b045e002c403851b1ba6143c2078e1d0af22e445b0901916ca033c0038fef0ab22e540138433086a13e429d8fb704863cf42048f6703ea07ec1a686c704ce3c9a013c5231fde09d443780ad15be0bac28684c107ee009c018427584ea078a1ddc1fb0b5607ec0fc86c7036a0d5422a41e3a0323d9c76b8e0f03ea07ec0fc8e171c9e1b1c79e8e3305de0e840f183ad1e4d078e7db81e2875b0dcc199c3e710e9033e0678b92833b0d5410840cf800e11440678eeb1dae0eb45b28f67172202b45b080cf1dae148c56f80071fde15645ca86351f6e3c9c1dd821106fa0dfc727833304ea370411d822f0016383c70d8579074221bc77588070a36374c10b850f081e385c71982ef0c560a3c0ce847b0bba167c6a743bb9c462d8431a8f271e7a40645b28f671b82201c28d8b911dae148c11d822f00162e5472782751c1e386c2bc8e3107420b842878dd3085e02c41aa84590a010eb65b28b611732001c2ac821106fe0df42998f67172a38946e08d37100e146c2918fef047608bc0b5840b06663edc7278dd30a1e103c70e86d30c560a3c159845f0ba10d8604d856a869b388c7278dc1100e146c5c88ed70a4608ec117800b172a374c13a850f1c1e386c2bc8e3107420b8219ec37307590ace1088f3d06e63c9c11d822f0016))))) (q (q (q (ReplayFast.packedGroup 6 0x2e74507872481ff192c1a180ff0379109e0fa8426896f2b342368aae89532b343624309892a0c221cecb99073a185c5a087190d1e19ec0de85b9117a29d2184c2ed0d65011e184804689430bd4161449986121cc2247c43906a912265ce8701157617da131cacf04c5116e03083f51729115605d80e8849b0934125402791c6009a017cb9f005e1312221c011001e171442686a2886721bc41e4195900e06521a7c34f0bd22e52218c5cf057e0c82199c40b0d0e2e62170c0fb01ba03d4199414d829a16e213dc27b1bca08bc11d8dc11b7e2fbc6f342538f3a094a052c2e10149081e1758206872f1d9c219431b872e2e52183c5d1173d046618d8118808b1b8c022409181220c1a148c6e30521109607e8424819b03345c8442f921214321fdc0d509410f264f783c887570eac5cf43f585da11521e8c4950885025649c8094867b0cf45cf40e581ca2e7a115c22b17350f1607d853e86f7166c5cf4303973e0f1428042a387a22e7a03ec37b00f908965cc82a30b190166181805883e707cc11240ad927202b2050c0a10ecd0fce2ab82f50759007600e801903d10f8e011801f03d108f602085a6812f025c015823c874716e40de88bd0de90b562f882d4834f069c5ca435987462e6a034c06f00d106560ca8358857b0af45c843c993f611ac41a41d984b607640c043b988da188a1d1c2bb07450ede5ca88570d750e2e5a0861701690de655d804117290d9e5ca884f09d90d7e40d8b9884671e8458a853c83ff1d340da407d80fa07fa043c08704650d666e98b951b7e14b42b44341944a2b3c1f94337935626bc5d542cb95b61ef215cc2b905950a46022847a83773d741e440a9852202a2070c25b04ba03841af83670375095e0b9829904ad0c764348877047d0a0638d876c846f0a0411b4313850e114c026815f084d0c4670b86d31c661a420cdcadb0335011640385c31bb6184c70c8489008a029214dc79f05350b8625382e0826b389409a4307836a0c1c3ea42fd9726353c35786e685ab184414d42cd87ea1ada0f4c1e90a5a2e52123c8c510f9055e5c88089050e1dfa052c8070b86376c309850f0822177470784a7048e055c05242c38316125424542ad87f621d203cc1b507ee02dc03c429f86aa1142146c8a70c1d09de5ce88ab0ddd08e65c882870a8d051e5ce8abb141e051a10fc3cb0bbd085e2a5828c840f0fbc1aa82b280130a7c00441ed859a0d2c1a441ad83ba075a0d1c0c107ad066634d8793037905be42387010a89051e5ce86fd14fa135a09ec60103d90236509821680c301845b08b9e80c32d945b08b9308120c042268061086e10e45ce853b08a220743fa83551576070c3ea859305862e44427813d08460664553823907c6150a030cb930602113454a808d07020df43fa837f154e2d4c5518a9d16b6018408a8b9280c32e440a38b9300c22e44180844d15462a9c25b87f509162e4c20480c307b22e7418e87d506aa07240d6406182de2e741be853b17220c0422687f5152a11540d1837d018e213c1c083f700c2123a0d1cb99053210c40fe84bb0fdd05be5c88301089a2e4c20483d9027a2e745c8884f060211341be8a9d15462a9c25b87f509160dcc1c08a95040e115418e87d506aa08e40e483f70c16018413b845b036e05ec2fc855e828f23140b784b706021fd4245840901860f645ce85a30a6e0c740e4814682df05bc063853b173a2e4442785a308aa0e5c15683f7173209dc0aa82bd14f2068c22d416f97220c042268b9308120f6409e8b9d1722213c180844d16b62a8c5a984b709162a5410f82bd17320c7426b87d502dd0b0e08a8b92834727841d4416f819217d20a3c7d506a905065a08378811b2a545518b9d02de2e4c22682d51722213c180840907aa030c43a83fb058611345c982d517220c0443a83fb08120f54061808d1722213c264895f0a1615ec5cc85a506de0caa046c84f011a051c2d485a5031e0cac20a814103921bdc29d816109ae0b441ac80b503462d4c15e42c3840e087c5cc850b0682132439d853f031d0ab64278b4109520de42d283b90afe23ec391420797220e5c24a8206843f2e444278b53153a2d6c15e8880828f2e440a3818f08aa0e5a0b7cb93089a0b545c8884f060210241ea80c3011a0bf42288aa3152a072410f816f173221bc41e81f70f4e181c156860b173a1324064845d0a86229c3d9427789ae0324305856d0e361ffa0c7cb9d0b72152430c83b6831b1cac2a4404d88a601340dd408d811a2d845cf409f85320cda048c18f03190236180855716ca0234048838b096e2e4c02d8499013e09cc16282c3085e0dfc3fa8277173a02343fa8abb109e0e040488b9316c210b4359845506320f6429d81f90c1601842478b990e3a0a6425d427784ee0d2418983110faa11a424544bb84321242247c86f091e14d224cc409172510be5c98b9116ca04521d5c42d075503be5cc82990931024e0fc842e811b155c1808b93011a024c21c842d00b612dc07744a986de02b40db43978b52081408e8584857b185422285ff0e5d03be204825f013e0e5c1878273057a0d22046c30117262d9402d84b710ea102418c830f07aa0d2424580c7018a02340c6407583f601d2041c08301dd0b561808656857b09dc15e82d480c3070c2d2835500c2150a026c0830099113e2ab80930872) (q (ReplayFast.packedGroup 6 0x194477c428f851e003a2a4c28f1df111ee722847a84f709ec70d454384f63872005c27b001508be1178e1a8a6b08bc70e451d845e002a1a7c34f0a39147e1a7851e8a4b0d3c70c451b900e146a278c8070b85040e081851a88871fec360406f80de2e7a082c7a70f4a0412052c2f70885011602280a486370c6c5c841a9944613c20c4c1890351143e56686d687f7034c1fd44ff96c22e7a26dc9390ac90206062808083e307c426d4047818e011a046c935011902563cc809485df0bd42ab82ee89f33b5c05040938af2024a24dc62b0935024e049849a8143028472783a0814302846e0823b045e13e43b381031a9d0286050822f0b86040c6a743759732389420585cc8143002c0508e1b0af2393c1d041b18206170a050ce4f074213e41ba84ff0142040c6a740a19c1e170c05080b91b7e1eec5b08ad50a1e11345cf802903622e4a287c7190bde2e72285cb991c4a102c2a144ff9c4a2e6400585cd081513e60058e1d0af1129e5c98d4f0d5e0a9a197c32f01e10dd67118b99001617342bc85251c1e386a19ac879066904d6253813481030dd40404301860220ca278c8e30dd50176175805c898f0fbc17a83d8828b10440a243e18112145c0fc86e8826b0f8409a44b385ea0d5a1dec72902620ef427b421389fe084c7f2448195b6041223bc1430b710f7e26a880b059a0f7a22ac2bf041d077e0ef8b9e884f182c2b6871b0bdd10462858914872f11545c843898ace15f21acc953173d0cde38c82ca861715f43a7885b0b2906160c28b9a806700cc0da42e9941e139a15cc7390141079653b81e484672cdc119429385ea155c24541a9887206a2145c7b5188a1cda13fc07d08d109865a18b37060504ae6b28d630e5204ac3f2420d900609845cc420985f20eb2101c5ab033908065cf8533089a07d419e41df885a13920dccb990a6611da0d8c0b107de0d5414b81f30d8d06560af8426830b0fe41ac40e387de0bac41940d982461eba05ec041092a0fbc17a85208173374c296854a81270c44315406f8b5e0842035c2bf0775014e0ca851e8097231456d87c080930cdc7a84029886a024a00ec3eb0345003e2ea85d710b63bda000cb9316ca353c0818767090200046e0801d1b8200046a781030ece12045ca81e1082210142ac800f1a6e17a46b28d630dbe04c4259856b10de1c64024401d9ba600a428784110b3e007434984b31a9e120435782e910de0d741c7864911210126202838f0c9a192420b87ec801f2e54007804b01761cc41ab4029973207d2000c001173207d2000c0491b822e540148b911a6e201c3b3848110de353c2cf834f0a1e35946b181311ba61b7c0c284b307ee0e3c0008389173900ae403850e805300a469c88070ece12045ca86af1b8217a46a7402980a601245ca806b1b8201bc0c280290056374c5b28559017a143c4248d4f0cc61d9c0be8b9b090219c433384110d061a4c05c406f87ee00040538b9c80a7393c5b2847b00de02ec0fd8b95089a014a037cdd300dd02e627883810dda0d1a037cdc10476376c5ca81f5100e0362024c049100d015e4248603164e1092024cdc1172a1d9c24080491ba6143c208801d0d2612cc2b58d4f0b3e1abc174806f001a015c00786c680af1564349868316ca02e401a81c310de198c5cd860306860e3c02b86650ce21c4c07f853706561622037c76707ee12046e080491ba6143c2088693003a12cc6a7859f0d5e0ba42b58001014e2e72007c00f002e0fda025c0b105e20fda024c767090201246e08b9503c210445c88d39104901260fa8b9910de388c0378b9503ee012402580c30a6a031c727839705160fdc23d8e2d002e0df47218e390d92080c36382b9061501260248b65172a11340fc80ab8162131a029c1f9052501263b3848103ea37045ca8d4f0156358c5ec85e900a634dc0248b6503f2077a029c1f51c461d9c2408dc1172a353c0558d630bd234dc02981b91c9e11ec071820d041206c2071ce0f050e385c7168e431c72080c0d840538ece12046e08b951a9e07d40558d630bd234dc090805307ee005400b8b6501c5077e05880e38d8e15641ab40ab9c461d9c05581df0ece12046e08b9516ca049c0fc81fb041a08242ac8201172a038c3638296840334dc1a7872909ee00140ee81b083bf383c70b8e4f1c5a11ec721840d1c7209fc1018201172a0a240ef43898c9a192430640a790de029c1c444f1820600440068dc1172a152405887570b3d01be2a88011001a13e4278806f0abe2d942a4456b973207d22b4c58108f5157e6a781030ece12045c985511b82167c2878dd301622e522a8c1fb0b5607d451382411731153e0fa817d173112ce70781f51c2e393c5cc8e231c5a11ec2598e428a9b1ca4098862f09ed152e6ed86128a931b1c1f781a28a8f1b1c0608266899b13345ce448183ea393c24045038a062e722a1ce311c8d150631e89968a7f0aec3144253941e0ddc12942a9959e0aa229ec52d172914365b08b9e8a17044c48f44f5837a192c30b87f689cb2e7c2998302833b06745cf44db82da181a267c87103790d665cd80890a2e0d62266c54118861542262c7010ea1077e0ef81b0866f0cdc7a941b3959e21c2038c071036513065a18b370b1d02163ce8a2501090c26216830882f32d0c59b85b1173d05de0bb81790f9908f611e8b948977) (ReplayFast.packedGroup 6 0xbd402084950602081c1918157118a01f45078acd07ee245c1cc89151262055422783dd126626fc319415582aa239421e43f793de089a1e4c14d172a0bd413f8061159a231402f83ef01762d941138915154d0c06244814c84ff05345cd8b6507e5081e2cd845b0872081a09ecb9316ca156c071855b173204f45b288c50f2a19b402f80bb07de0bd417d8357044e07243e58acd08da245209ec14d16ca156c5cd83eb060202ec1b9866300be0f241c1409f81f604f202fc09f00bd07f65cc81730b0501f617d827f00fa05560fe815481af192406b41379aca04dc22283fe87130c3c1a4428d8afa0a341c441578736055a1bac00b06e901f603e83f905e614fc0da43d3973a2c9c30c85b90c090f3645584d4872f04ac1ad41218d361e4c09042ef8abe103c23242a59aca1b7c6b1428d9726353c146429b8af60fda146c12b07a508ce7708ef30711083671d820d1c71008601180210fd503f606e80df0cdd006e07d80fd0cdd006600c801b0fd507a65cf8a110465056676b82ac82af017c0a6cb9f16c104863d881e880bf017c5ca88470e022aec1e640cd8c2217cc14d405f97220fbc020805f17260332086c2dd2032056202fc5bb02ae009c152810d17322e4c5b284af01622e4405d81c500be0bbc234815480bf055c5c88b6507de2e4c2e2810d17320a64090805f12723c043f288f90c2226941c3405f8bf61e7c0e284af00822d844628acd141e02ec5938ed71fde0a34423870105d21f3419682f9120a0e5c0a6842700bd0a365c88b930a463cf408a8eeb1c9e34e427884a71a9e16142c0862b102613e414783ed0bbe07846e084050b9e3b7c146443d87de164c14b442781f20f62146d0190162148c79e8f67087a3d247af82dd056a1e145cc81730b560c1a086cb6517222e4c4628acd141e12bc0ab802706ee2d042138443021a04442da828d065606dc30e87cb061a27a448289f7134612e2221c157004e0a943ca88c5012a24e430e8443105d12e63678aae884f02c405d859705de061c247815b084d12be5ca88470e022aec1e641e5958a2ad40f2415782ae2e54423870115760f320abcb9b1726055a244c4af085a06b2146c84110ce1fe42c341ad830e159a0d1c7210b55013e02781ac832f12e4146418d8b26068a089cb9d172a2aec38084890319027e0cb809f02262e741bb80270a6d09f6175827c84a702c41aa4197973207d404f839b17322e4c14c853302262e7412980270a6d027e1cd81970f2a2e640b9853303ee044c5b08b9d004e20340e18b93013e16ac18341978eca212441e41138bee193432484170be22e643278b9301861d943ca85dd168218ec5cd837304ce090c02e82f913f619544628113037a065c15445f78be21d945cc8795109220f22f8cb9b07360dcc2998b61076517a62dc82a88bcb1ddc2e5430b86163cc22eecb99168218821cdc84907361e7c3b286491079173e71285cf1731110e5a0899508860d0c38887f689c30e1c24284e087370e6c5cd8b9d004e0a920bac8c5159a29cc0ba826a82ab056c0aa439b90920e6c3cf86490eca20f21cdc39b0bba193420b82408bbb0e6c3b2838e873717941cd85dd0ab117965cf8b608bbb2d940618b9907ce0dcc1eb81cd173a23143b182cb04e90e6e1cd8b9f16c1176e0fb883c87371d94424839b0bb62e740fb88c50ec60b2c13a45db8eca212441e42a58b820a922ebc5b9033d15165a1814484ff0bec13f43cd8eba15120cecb9f085a155c0ce41a5834a0f32090cb93017604822eacf29019d15ee00b80150d8e0c12297c57d08c9075606081d480bb102402e419183b60642004c52f081a002212fc3e705d6097a21ec0cf0abe3c9c2be83ad1de60bac77542ad9dbe10f20c8c2ad0af503fe4408191088a03fa2e7c55d0b9d15462ae877687630ec40f44477857e1544279414d88ee0532084c10d021115461ee8342892f2d845cf443d8aa210f2084c109067d0f1e30f8b9e82432e4c04c8123024103565cc8299092d034e06980d5078d01c60af80708ba32e64712840b0d95119e20584668b9f38b42e5c40b0fcd170e707858881072e4409180828b630224355409f813e2e62128c87910de09422a4cedf0a9104ee40e813a87ef2e7c1fb80e48b5b1e6c0db45a38056141c4218eeb072a04ac16c459f86ce0d0a289cee10a25166e0308059172911e628f85070e52106a0f6c4bf00b610240f6435f973211e41af459785ea0e422b3c4950525146e1f6840f08e102e611680b91b81097629682ab0a0d021e12e80868a13374c2b3443d819e10f4207c85b1de508b628d8613081e1e34015422793f6142460983d881cf089c11680e68b2b141c11445018a022e7451384e68b271b1c17b8355172607ca0a6cb430b1a05344c9447788ee16365a1853314e508860de85b9044116263bb87e708f6102c2bb45858c261af408144f397362c9c2b941b983fa06e21e3c537109e13ca181cb9f060614045cd8381078d05be0b78b948b0314d436945779c46141a2b5cb991c4a102c716842088bf3b5c067843d0d9a3bcc1f182691dbe157422f41038206184c207878d0555159e0d88ddb081e02e46e082aa8acb14942ae852d1b81024e2e480928937147429a85790da6126a153c1b1054d10f6787843c88cb3c3c23244719e1e11c22afcf0d08c9003e328800e8aa3))) (q (ReplayFast.packedGroup 6 0x4a62268b650251054670780b91c2e38947168b9908161f9c6e9802b095d04a60a88b61173e0bbc0dd828d17263d9c0a88b61173e0fcc7278fcd173a10ec02485231e7a3c9c7078d370172385c278822f062215ac7128e2d1732102c3f381590cea092c163834f0796177c16e82b50bd62d847db884b1fce0fec7f18fd31f82189c7a28f310252353a146cf671b7e2e740248fcd0876148c79e8e0f1a6e02e470b8e251c5a2e64205852d1ba600ac283822909e208bc188856b1e4e056433a8eeb055e092c163834f081e177c16e82b50bd62d8476b8edf1f6e3bcc4258fe707f63f8c7e98fc10c4e3d14798828c85df0fcc5c941bb97263d9c0a88b61173e0fcc7938e4f1f9a2e7421d80490a463cf470780b91c2e13c411783110ad638947168b9908161f9c0ac867504960b1c1a783cb0bbe0b7415a85eb1ba637040158b9516c23bac76b84af03761ab47f383fb1fc63f4c7db8fc082a3383c69b80b91c2e13c411783110ad63bac5ce8ed710262b6c507887116ca3d9c7f78f3d04960b1c1a78e251c5a2d845cf8b99081601242918dd31726353c72787e7081e177c17784e705f20eb4793815908be05440158f31025236fa177ce0f1a6e02e470b8e251c5a2e6420587e709e208bc188856b1dd63b5c4098b61172a370422a81291e660bbc0a844658042006c256445f9c1e385c7128e2d1732102c77587e7095e117c79885e102a109d6775862b1026056406787e7041a1b32119c5f9016506ee7078f311e8a189c0dd8f511ea60ed42cc89b908c904361198f3080932e4c2268b9d094e2b545b284b903362e645cd8f291a6e13c4707822f01720c441258ed708fe385c2b5834f079638947168b61173e07d42058a0f10e223145ad8f3d08763f347b38fef1ba62e441d6827505f21b14174820716a613dc5ca8dc11a9e3edc373847904520564086841f09de012225ccb9316ca2e6c5b0844d00bf2e7c02f83ac894f2e4c5b08b9f17360fcc5b244799a6e2e4423c850688ab374c69b802b1732102c7128e0f094e1152232c7e508c904a67758ed70172385c71687e71dbe3bcc6e9857d025204ac37344af9dd63b5c76f8ef31732102c7128e0f046604a429e85d0894f2e642058e251c1e34dc5c885d1108611e6341851f08f203ec27b449987520992232c41b0ba20e5222acdd308aa0f8c2d144559dd6374c1ca86850b450cfe08f833e888710ec7f343c38786110c2f286b101fd113e21d82d2874b13dc28f41578b82055a194c3a50651110e2e583c284cf0bd4133443d8c4e06ec1da84d30b310fa67a283e88787388c7168b990fce0f0c2c440b989e202e2213c5430da50f264258fef07910ffe1ff822c884b3fbc2de43fb89f6074c1fd42ef8e660bba207c7330a35015e02b8b9c880b0df404843ff8d7a152a1fdc1c703410fde7a280fd098505de08186bd02ed04362ef86750bce04321e4c1ed1fce0f240d043e98fc60aca1e4c5bd038d0e667e082b2869f3b5c14742c9859217b2180c2c91fb10b4e38185ec85671c0c7ec42a79e963d8214dcf490bc50a0e7a48f6084ff14742e6424d8b921732125c51d0af1002e0058578843b17242bc41eda03216fa0e9d01907d1071e80c85268373105c2d6409f81ba027a004c553001106262d88b9a83070bac0f641578c9a1c1a069c0d31721050e1268b98827b06e45cc40ff80f60d3a06bc1f9031101f647483fa80a30b4c028407b845a149201ec07b0079017e17b829a80af2d9402b80bb1725015e02f8a9305a62e4c03e814d07de137c1be813d004e23a4406805702ae283c0a180b1053210f42d781c902da087425b80d7013a092c275860680bf01f40a682d3159a050c020805707a20ba45c9843d0306169a02bc07d0286055c09e81d300ae05340e340579732015c0568377141e053456688c5004e11b455781b715720fec2ac8b9316b603fc02f8029122a27ec055413d829a2e6c1f58373027a2d94169864701762e4a09ecb9b027a02ec5c9413d829a0b4c1b983eb00a204f45c941c7822a2e4a0bbc2a70c25055e0ab80bb1725055e0a18177038e0fbc0a682d309be23943eb8b9b172610f40e4821d02da055c27581f0838f2d940e3814d022a2e4a0e3cb65029a156403e8a0f159a2abc55d814300820f44462814d00be24544fd8b93017602ac0e342398206370455d880082ef05dc5cc8377029a2e4c05d821d04722d945c98115029908e6169807d141e2b34557814d157223141038b9916821e5402f891513ee27a433b84fc843b0be446283ef08da0fdc3e54207941e2ad45628aae82ef05dc5cc837704aa11b20bbcb9b1726053410381770ab1081e5cd8b93029a04f42ac4177829a0dcc1f582eb056504f64628acd029a017c09e891482af07d411c821d049d05561e585e082872e5403e8abb108e1c043308781029a143c5078acd05a60ba41f782f9020e238c406814305f205341d68b9282872e6c5938155173207d40ab82830ac2088438d86010f9a0cb40a18b930176093c1fb824682af2c9c5ca8acd05d2238c3c08107101a0be41f78a0f157605bc42387010cc2053425b832b0bf62e4c0bb80bb068608841fb838482ab2c9c5078b951576211c38086610e6a027c2fd8425044104f64fd89ef04d901f603e8557029901f65c9814d04fe0f2422a8499164e02ec09e820f07de) (q (ReplayFast.packedGroup 6 0x238c406883d10f22a4c5cd8d4f1dae0be4226846f1e7a0df46e98b93118a2b345b086031c9e3d9c5ce8fb705aa10ec1d782a501660acc19f8371049627ec04e8fcd02fe04f429d446f97262e6c5c88603109211bc5cd8b910c06212417c8875059a2a4c059812a88df0ed45ce803f97362e444248a0f004e0ebc406883d10f200fc2a743cd86ee0f2e04681b6867f042448b811b067d0f165cd8b2707990ce65cc88c50d4e1bd438d833904250c265cc830907350ed64628642807f2e6c593860310920cac1b881b70e76027426d81bd007e046216ac80d17222e7421883af05aa06da095cb9b17222e742188b270789012e4f7804a80f73bac69b84f1045a14d41a785d90c5604ac03d43979f9a09e20bac5e7072d05160ba8144871b374c01580b90b9e1a0c6e98d37005602e47128b910ad2173c1c6825287630f2c10f82ad1ea23d4c1da83b10b9d10f6289830a88632e7450783d28793148c21843978cea0b7413c434d9a6e04341cb84c286030d3407a8300821b3bac086434d9e4e2e6c313834d06033bac21e4279973a3edc21d83c8849734dc2788dc1045a14d4125807b0c560ff47758b951e4e204c180827905ba0f2c15a83c88603370469b84f1045a14d403d862b1dd6204c5ca8f2704f20c045cd428590261a74297829b050a179c79485eb0a4611ba142c4c308aa083414244719ece1f1c35640e188a60384429445f9fc6117a22acf3d08a9076639681d8850b179c14243c98bd60f22142c5eb050911be33a828583da0b740d08135909610940e34045808a04d4770828487ff13c41ff80b888bf3fa427d41d39fce074a212cfe708490fb67e0859c83db3fbc0f6429b87da0a6a22ac47105350f2e1e5829a889f0fb42ef444387da1782218c4710bc101ee03d8672881f1574339419183222e420d1c435034508de3ca8236831b0fbc0c640ff881e03fa109c213173d077e0ef8b9483731cb40dc442f802215ea004c4bd0011103e0bb856487fb0b1c1a743fb8c56024c1a743e388121dca1e1c6c707590c260fe82128317062c18443ab926620721d2cb95109e13b43a98782807300e45cd41d983b206da1c4c40905d6054443a82cf897e016c1e082cf0711095e01782110b5614cc237809b0436095a1c6c3e307790d8e4cf89e913c20d8a0f7c93303dd0dc619583058a6e1bc2124c0b1033a2d84304420b972a2e6c55d8b27049107be111820b103907ae6f28de703d607ba13ec27d1721020618280810d8d0ace42b82b284932e6c3018249068a0d1a1b2ced705590cce2188572861b2e5442b8740860319d41418f511ea60ed47a289b90fca106c79882910cd10bbe47188e910de1834217802c82ef05dc05c42cb88ca0d6a159c7790b521312157cb61173d0a9e3888b4114fa2b3450786a684d309a43f340ff8b86078407f41d98e260ff20b3c16703b10a8e5cf8b3714222c4c49b82a2851b033c1568021003612b42e7427989e208b429a807b0ce618ac15680cf08ca0a42129c07b1c59091642b8701065908de5a0871910de13d2114cadb118a21c43878a2704c20b2a109c5ab09c908363d582a683b3057c0ec420b818a031c2d541bb973626940dd41df9b8201ec70783c2837717fc26a419d8052094a0a9c9fb08120512090cd4f0a3d03fe7078dbf045a385c5ca80ff058204820a8c2eb01620a7a090c7e70d92383c2c487e706660482098c7eb06ca09c411b40059c1e353c0818e171c5a2e4c69b81510fce11ec00282790262147a0a8c1031c2e34dc5c88e2d0fce11ec10683a4829708bc125404982b2012406741299ba62e546e0802b029504162e2838c814b00843ba40499c1e008400c801b04f212b42ca4039890606f2016c44d005a2e5401c807f173a2e441b3819b172601244378b61173e2b540138b6500be02942168129020902965ce80391722012405680a482530d0c0cd81f50446155439d8783037a27844f18617061a2cc459f87e9093100b65ce8b9100922d8401c8129005a2b540138104805b066c5cf842d0aae07d4108802d172602b4437802705ea1fcc1be83550a76070c0a986a28297141c3588478820b21bc5078105073904a60248b9d00722e4405680a5804e2b5443788c5141e1c645a084810cfa197408285610d4e28dc2dc8801120a0e2a01ccd3709e2383c11780b90622092c70b856b058e0d3c0948b61172201245cf81510aae2e640fa81df1e4e0f2c2918e251c5a102c01c8b950a5a374c6df802b0a0e08a40ac85e1109e2e7421682230a66163c264873b1f6e3bac5b284571ece3cf45c984f70bce19d40b58ed705ba1b3476f8ef30afa3cc47a286271f820c04227844307f6353c727821280732e44024812916c22e7c5cc81f502a2155c2168223173a077c299858f09921cec5cc802d092a2e7c2ab853303ea10b42c785150992088c1d5837103be2b545b282f506fa0dfc3f9819d0942029401c8025093e12ac15f8519134a06ec122814b035506ee3b5876d172621e438d853b041601545d44151889a13c4707822f01720c441258e170ad60b1c1a78b61173e2e640fa804916ca04a4299833d1e4e0f2c7db8f671fde3894716840b0a462e74775843b17263b5c0b58e4f0fce3b7c77982751e7a178433a85e705ba0b4c0f681a1038e16f47f382b31f82189c7a28f3102a215f46e081470d99) (ReplayFast.packedGroup 6 0x2e4322842102960b1c76b828f06a62e7421d8b911f6e2d8472787e70a920d9422185e71e7a055c33a8fcd05ba14cc16981ed0342071c21283990c4e3d14261851310862e4c0b58d4f0252014c0a383bc805f1b642bf400796ca05345ce8b91009e19343248417000e00bc5c980c300ba2b341b983e700a2113412189fb118a10441538b41055229ec11b404f972200bc1c7886f005f1134003802f07c62e4a017cb9d1732001c5c983ad039a0bdc17c842f118a2b34775802f1a6e13c40ba8e4f1ece2e4421d8a0f040e2abc76b8abb15722e546e081e1045a160431583fd16c20c2448a89fb13ee353c01f83c30272084c7db8fcd026e3cf416085cf050a08a40ad8234805f001c0178b9517262e745678a0f089a0824273402f800e00bc5c983e3089900be2268b9d009e030c00383e706e62b3c26f8ed717263cf46a78b6109e205d405c85811c9e18ac1fe8eeb1ba62e647b3843b05aa0ba47948dc1071a00ac0ac869d07620d3410682dd05be00ba027cb9d000e2e4c22683ad05f2353c0278f2917322d84278817501721604727862b07fa3bac5678dd31ece10ec1748ed71b82204c1c6802b051a1a7422a834d041a0b7416f802f875a073417b83731ece3edc13c82d31f9a07b4109802f034203141b081c70726109479e8f5107d1013e5c8860316c22e4c5ad88c5159e2e64003837310920eb4217811b05f20bdc0e683d116a6016c2e083170e8e0e0c4fd89e90486031429d8213173a283c103880100c621e443481a5009e0ce2031c76b00c62d0c597826100ca1b3c03687870ac5018e37a83bf0f0e18d403681aa80b70eb40e682f705f223145ce8b9116c22b3c4248a0f011a0ebc4068371036e20f40e284db10f2084c2eb403f8026031405540079722001c01f864d109205f2027cb91088a1d0c1df403f800e2e745c88b9b015a0ddc23683cc800f11346a780d1172610245cd803f1dae2e4432681c305d62e645b086031c9e3d9c4248b9d164e0c34047829900b60784003893b18c60eac0c888750542031408385a10b4a0b3415f88ab0472370429c8063009e2e745078b910c0603d40e880a907a5013e0278fcd059e16ac037404f9a6e13c40ba83a10b0218ac1478d4f17362d842918f27172213dc16085cf055a047a003cb9301a2023c02d8b99053200fc5c88b9d061a2e6c5938a0f081219340e182eb02020fc40bf8875018a0df41aa85af027205b4003807d1721001e09583dd028e0afc00381b300b62e6414c804e82572e640b68b9117362e74593873b0c060d0c0de84f3039e0afc203834b03ba0cec0eb411f9e7a055a080cb9b173a2c9c5c88603109214e4059834704de018c09581d101530b8c24e80a8811f2e6c5ce8a0f01a22e4c204803f03860bac5cc8b611722023c1f8817f10ea03141aa8101036616ac0b8830682032e445cd8b9d164e2e4c06882eb011e0fc443a83810e7604047b38e4f007e353c186813d0a463c9c79e81c317320d54204817f018a34dc27880b90b0218ac6e98ed716c2180c1a184f7037a13cc37381cf057e101c1a582e3095a058c2e782ad02ae3f342d58306820300fc0e18b99172603441758b9b011e0fc443a837d0b5e3cf45c8840902fe278c4f08e4f1a6e13c405c85810c562b3c3268d4f173a04f46e98b271dae2d842918f271ece212415286930b66168437382050b9e1b6c08e889d023e0ab43b6887703ca055c3aa8445047e2eac7e681e70a6620542c5408f9c9e34dc27880b90b0218ac5678b9b17262e4401f864d1a9e2e74186813d1ba62c9c7db80d108123b5c0e182eb06a638945cc8b610a46180c7938f671092034c04780b31b82041c080838d07a2081c1568b5302aa179c0cf893b18c60f1415082bf01520d2c2a684ad06b6144c26185d305ba09e47e681ef078216ba0cfcb9b068e15c418e874a82eb38945cc827f081504f627880b90b0218ac24d8ed7051d00fe01f844c809f060c299804e807f2e740688b9317360ebc1958acf141e10241758b991722180c42488c5004e2d6c16a880d036e0c1401f883d09b602745a980df01660d8c43c886907e205fc1df8875018e0df414f85af027a067a0abcfb702aa05d208dc10901660fc443a82f91236046c08f820481a311340ab8b93118a2b345cc8b9b1722034449d831f03861934474807d0b8224544fd89e9130e261412180c5173a2d6c4628acd1722212450788011572092c2ed82e10b56088a170c4a90dea11141df82e1099d0c7e5cd80d106560ebc5ce42e190120b82068c15717262b345cc8b9b16c22e445ce8a0f075e0b5419f80d1038623a403e8403061a12dc41d83d1063e06cc0b981fd0b560c1a18fcb9117362c9c39d8b9905322314301803906860fc42798333057e28d40e6831f0b1a0dac223433f97360b541d78027141e2d6c4628acd1722180c424803f101a037c06e833f06c60dc441e8b53131e092e43487610949055e2268e4f049623a45c88157172a3c9c5cd8ed70172374c6e0802b09e216043158eeb10260a342918b931a9e0e3434e834d0ba60dd41fe81551ece0b7415a8b611e7a3d143138b9d08760b240f681a1038e10947db8398869b38945cc84c308ca0d32125cb9b04960cac1d78b9c84972e6c1258b9d05ab2e4401383af0a6d092e5cd8b910c06212412583b5007e2e72125cb911092)))) (q (q (ReplayFast.packedGroup 6 0x23c551845d02260afc3008081064215c45cc84750d1212140fa850501cd041627f8b9b06e601b207bcdbf1ba60aac6a740a589860b2c185406d80da015c5cc879510de2b6c5ce8a0f073901b65b283ef00da0bac4158b9280db02945b280f716c22e7c02b8acf07de2e4c05d844d16a601441eb8243020a07342c982f705e227ec0e483830b820cac08383d100da23144fd8b9f159e046c280875f168612143e8815315060c7208dc8c5159e1404131854480db2e740e4832b118a2b3c507814502f201b411e4107959e2e541748b9c820b07342c98435042104065ca8b9d164e1e0455d819702dd03fe10f86450bce001c2f5867503da0b7409a80d081db0ccc28c80ec81ef2d945c9844d0b2d03be0e380d183421132055c701108e2c9c0db880d0c5a17ec19681f504a1012e5ce8591075e24cc02589ef07de06dc2fd82f5118a12540208b9d164e2b6c314832306660afc3dc8343141e0f72054c601066502960528b6505d621445c940a5814a2d947b38b61173e015c2268adb1dd62e6c79484f91dae374c72788c501520be42c981cd05ee004c1098b931a9e2e741148fcd033609b428482e9084e27ec79e8b951b8218ac20882ab051e204c20f828d02ad02a61c88b92814b11345b285971725027e0c98574806b2b3c0e181050069026615f84f2811f27ec4f784c6810f1a2410540818e02211c04f406f80fe2b6c437867b16821e5438c84f501f6283c2b74065972a36fc12e401f93de03da00dc4c30036007a02fc28b0e4500ee179803a80b71df43b7404f9e4e0ab434e8f27173619d414183f7085500ce6a785091ba60bf412986b108e500be29185d2804700cc04840078c56001a00fc10d09860294421400b9e4e04347a2802e800f05641348274800b002c1ff854280072d9402d8559000a2e745078b9316c2000c02f8240800b008c0038b9d000a0be4175802d159a2e4c5cd844d0006283c5578abb172a23145a080290d8e00fc4fd8411071616e41544005800a2e7c5b0400596ca00145c983ad089900160018b9d141e2e445cd80ad000a2aec1b784b6800b1134037804f17262e545b080050812007c011c003173a283c1204005972600141d6844c800b2e740018a0f17222e6c0028abb06de02b425b4005973a000c0cd8f271e7a001c70784f1045e37041168311005a013c72783fb1736148c10f844d118a000c7758b9d1dae18ac4098b93172a02c45b08f6703a210ec0ce8fb70bce007c4fd8bd9071619bc067867505ba0b4c0f681a1038e10941cc86271e8a130c34e8001000a095c711401f833a21d41f2802902d2002414480b102be007c01181dd07aa00fc29d85ab02c214a4225845908c2060415b827106320c3c26c404f809e2d9202ec55100b9013e5c98b61173e013c1d6844c809f2e6c5ce804f1576000c5078b9106de02b425b404f97262d845cf804f075a1132027cdc1172a2d845cf8f6717262e6c793806500de393c2ac80811f9a34dc27880071c1e08bc11683110c56024c5c880031e7a148c5ce82a7077a353c76b82c101fe0a3c0274081833a00a41c4406f80061c645678b9b16822e745078b91004e1a9c056835d05de06e451b8aae80bb172c02e40659736148c7938d3709e2001c707822f1b8208b41888b61173e3d9c5c98003173a10ec5c88eeb054e0ef43668e4f0c560fec76b8813019e110c2ac8f3d0cea353c16e82c103be0ad434e84c31e8a189c16481ed0342071c2128fb7073101762bb847a809f05640ab400396ca000c5cf8b6080072e740278abb0006283c2ac8b93075a0be45668aae809f013c5cf8b6080b72e7c5b0404f809e2e545c980b100062e64003840b09e2383c117850b1c4a370411686450842052c1638ed7051e3d9c5ce843b03ea145c1b98289010e393c3f38b61089a08041f183b301023f3479e8eeb0a5614c47db815b02620a12001cb65173a2e6c00182a2805f3c9c1804003889a3b5c5c98b611736016c0018acd000e2e642058e25173a283c7078d371722393c3f38645045a37040a384e711ee353c01781768007001c5b08b931dae016c79e840909e2383c117850b029611fc02e828f1736148c7b38f27173a0ab456688c500ca2e54174890700063f340ab400388120bac5cc804f053207d407781730a6605ac0c181ef013a051c1af8003133101965cc81f51ece013c058803f02ae3f34014820280b713c40038e0f045e142c0a5847f1732013c02e828f05322e6c29181f51e4e2e745078eeb159a2314409805b00ca033c78080210032114c08c809d01321fac223858d048e29fc47881670f1e2aba02dc4f1000e383c117850b029611fc5cc804f00ba0a3c14c81f51ece3c9c34e82ad00b6130c010801908a63cf42488fcd02ad016e793800709e2383c117850b00ba0ab40a5847f051e204c5cd869d07923d9c5ce843b0ba63cf416e805a80cb2e6c79e80070a462e64793840b1c4a383c0328f67009e08b40378dbf173207f4299824880df3f340ab40658c8a393c3f340639ece0b7415a805280bb393c315405b9e8a0ad402d402f9aca358c152802e809f013c5cf8b60809f2d94003804f005a11341f18b92809f2e7402782a31735016e3138053859207b40d081c7084a3edc1cc404f96ca1134003802d1ece2e6c2918b9903ea3c9c2058d3709e2383c117850b1c4a) (q (ReplayFast.packedGroup 6 0x1fcc2458477004900165b08001172221240018557085a05f45cc853302c10006037800100f62e4c5b0803f1736148c6e9800509e202e42c080531c9e18ac1fe8f27172a353c6e0838d02b205547e68b651ece3bac5ce8fb70876179c2f58ed70d3a0d3401782dd1096039c34b86271e7a3d1201fc08517220c5c0378b9b173a2aec01382b30862203401f407b972221240be4001800600042168b61172601ec001800109122e540378b9b012a036c2368081173901ee5cc8173060d00fe26d81b680032e745c8839b1f9a01bc5cd85231e4e000c5b285571ece014c4628eeb09e210ec5938ed715b6066c0ba8a0f16c2020c4388b93092a07840c380b11c9e2a9c1d08d4f122a27ec01f8469035a128c0df8025096a0afc25d8fb71e7a3704116807b0b02087c31585e70bd6021c69b8dc1045a2e6400185570002173c1608d651ac60a241e78132810f1a7402782dd1096039c34b86271e8a130c39381aa810701bc5cd8027141e2b345938b910c06000c5b2855710920bd45ca830d0e022aec40687cd065a0edc18d815d107e08843fe8b9309b605245cc8299036e10540fa8119039221d404d840480df000c5b283f3172501b63ff858d0f5100c60018557086e10e4018406b8812000c2ab845b016200fc23440439096010a029c06f00da1134029800305da2e445b28083018609f40ed8b9b07020df41bf8b930062102421c817f058601ac1154083973a2d9400182ed00da01bc0418b9308122e6c4d28b910bfa11340298b27027603140638469010e0e041be82c301320eea043c00305da01b4037808317262d945c885fd173626940298409089a2c9c09d80c5018e11a406e80fb01ea08dc5cc8b5b16a62d8454e8aa3109221d41ef8415057e111401284a105a216340b0408396ca014c00183f3172501be029806d00de020c5b28087172610245ad8b531722212406f8003153a2a9c5518a951736180c24a844d05da2e7459383af011a14dc05380b302122e641f8817f10ea0314063838106fa1fcc23483550b5e122c1dd82bf0a32140c26680c914ee15b42148280813f047408b408780a601b45b28003089a0fd421b843902a22e4a041c003152a01bc2188b9a8063000c1768451053e1fcc018406f8006014c5b283f3172501b6226800317222e54553806f00da000c0298b6507e62e4a036cb9b16ca021403686490c9a040429b406d97262e6c5ca80531722215c2fe808500da03345ce808197220c341e5406f80062a545c88b9510ae01bc001805316ca0fcc5c9406f97360d14218406d80060bb45c88381065616940c8406586e6097a029cb9f16c1012e6e980648087074c34b808680670abc0198b65022a2e4a019cb9309fe015c56a806d00a6015c56a806d00660e041b98b9b118a180c021886f0cf61c641ae838f015a2d041328671082e0aa40bd82370686027a021cb9d00da00cc5b2837317363cf41c08c131ece012c02b8dd3075e283c59380270a6e353c041806d00662d9479e83731e4e2e6c2918ed709f2393c02b8dd3004e353c28484270c560a3c10f8eeb10260e04040843b16c23d9c025804300de3704155828d0cea0b7415a80a500ae374c036803306e62e6c0138d4f070202040378dc1055614cc2848849075e14dc41e8879164e180c79380bb07de010c0208eeb1dae393c14381f501b2132c3f584c30d3a173c6f386830d26106c3ac8347019a1a241dc40a59e8a189c16481ed01a2071c2128fb70731020e7e681b301060aac6e08abb0e020acc25b80cd0441020e7938b9b0a463b5c27c8e4f00ae374c6a78509084e18ac1478eeb10262d840258043051a055a029cb9910de19ec1ae8b990e3221bc3ca838106e62e6c5ad88c5046209540938b41044a18e420b823705521fe44f48b53083900ce02b806d006621bc56a867b07020dcc5cd88c5168205040558b9c806701b4609838106e62e6c7938b9d1e7a3b5c27c8e4f00ae34e405c8dd3084e18ac1478523043e2d8405d8e250d5e012c021804115aa3bac5b283af141e10ec7b38d4f0066001c2b486750d3a0b7415a82870106014c3138f450986029478087e51b82269455d82e9096e23c41c240ab941e17a2054c27b1c4a3b5c21383fb01fd02065cd8027164e015c56a879d0f3e20b4418880d08da01f42e080f309a21a243c1406f86e62e6c59386030a6609140fa824f0e3605c43e983550a6e070c1b8809d0155012e27f8b9305ea01b40408381008612540208ad500960fbc60980bb0646131c4fd88c50f7202a456a804b017601b460984c713f6010c24a804107de0c8c46287b90102083c02a80bd0fe60df41c0842d0526127c03740a9973a2e6c5938a0f036609641a180a881cf074c043c45f01dd01be15f8b9b173a09cc5938a0f058a0f7416b834300dd012e0408b9b0096010a040c37300d901be5cd857301da1804092812306d9010e0218b9f16c1010e082806d07022e4c5ce8fb716ca3d9c609837301763cf45b08043010234e4043805700de2e52043cb991c4a3bac76b8e4f00ae374c6df823b172a14b42a585431a9e0aac207862b108e115c5c986af0522013c16e8f27020a1c0455d8661085613e4147821f0bce0d6c005843b00a502063c08b95108e021a021cb61172a211c5ce84570e022aec330806d06860dcc60983ef164e1e04021838105ea) (ReplayFast.packedGroup 6 0x724236814702a5017e03f805e80db10b42ab87f50d51017e56d8b4100bd01ae11d822f06220ae2033c59717250196235808e80c32d0c2a0405d8fd6016e2618056807b0fbc1aa835705e21b1c03c803c80af3cf4291847c80a702dc197403980720e9a01fc1f506a20d2c01f404d86fe07ca006c005001a004c05f84b2808b035c382871b00b500266df8008807f114c1438195009900162ab800480472aec011403b97360b940c2403981460622018c3ef036a1b1c01b8520805f305c065839f08261064220402d973214cc0b5402b87de0ac40878b6507b1009602b800080472e54143849d06f2069a004c22d0c8a11cc70780090055003e5ca82870082125411e8077007606aa004c0571ba500165b08003004610b40008b9d172200145cd802507020df41bf8009005a062c5ca8367109e115c0178b9b0a46000479e8f2709e2383c1178e4f0172024c188862b172a14b46e98dbf00560174007821f173a2e44427845715760d9c0168a0f0876102c2aa8fb7074a1cec0c789db1dae13dc7b382ad0bce19d416e82d300622d04391890d028100c676b8fb71a6e00ac29180011e7a2e7421d8e0f1c4a174421e8f450c4e0e6407383ed05b6166416c8d4e805f2e645a08723121a05040554025800a2e6c00182f5004610b400081610a6611642318461173221bc012848901ae00b432e85c516ca2e4c204887508a200bc1a44025800610b40b08533173a283c0128b9480130dfc1be838100060bd42168b9d141e2e4424487f5172a0d9c3548abb118a2d940128b930a661fbc0b981f5079e1554004818f02820a5412784930432015406385f4805f0c3c17f4025973a2e641b782551722009c23681d90a6e1c22002c003004610b417a837301ca00140b081fb172a116423085b7094100165c8884f0006008c216800501ca0dec0fb84331731008e5b08b9d141e008c000802d173a00bc5c980250b76037c5c880dd00722e6c1b18adb118a000c018803f0392035c0138b5b0e3614dc537876d00ce027a018c023000200b45ce819b173200bc5c9802501be2e4406e803917360d8c56d88c500060bd40ed802716ca2d6c03e803110ea05841668b430b1a0d040338233036d009601c8b9b173a066c5cc81f500060bd45c88a0f16ca06cc0188343008a0e041be837f007e0b0c06b80250e360afc135851909921302022c03917362e445b28031173a283c0d9819b173207d42048003092a231417a81db10ea0f540b081e3059a031c0628b4308021e0c1d183410e3624e419581bb01ae11b415f883b03fe0cc4192403f80061fcc4364039973a066c5cc81f5000618d421b843900ca2e4a017cd3709e20004707822f1c9e008c05c8093062218ac5ce819b1732102c71286450fce003c56d88c5005a0d4c6e98fcd08762e445ca8dbf06ce14b40178b9b1e4e148c0ac81551726283c5b28b5b03663d9c5a98f3d0cea0b7415a85eb00720e0401f80fb09ee353c0228ed709860b647a284710b32189c04580e6807f0d0c0008b9d03362e640fa8adb005a1b441d1857f165e23fc47d84e907520cd4270403988122e44427800305ea2e740ed887507aa0b3406380c5057a11a42c68160805f2e740cd8b9903ea000c31a8437087201945c9402396c2008c5a08b9d118a0cda011cb93173200e401180030162123c0354023807e2e740138b91172a213c55d805300022e7421d8fcd00723cf401f852317262e640178f2709e2383c117821d0a16393c3158003172a01841fe821f081638946df822d0c8a1f9c0ac867517222d947b382dd056a17ac5078acd15760574462837f06fa0e040118ed700da393c0008e0f045a19143f3800b00f6210a036c6ad01ce3edc34b406b83e20d52029c31b09621982011cb99053207d45ce8003172201bc2dc81bd0046163439d84390cb100e65cc8fb7172600bc7938e4f09e20004707822f0a1618ac2058e25173a283c01f85231f9a000c17a843b043a2d947b38875059a3cf4036806b1dd60ff410f85e70bd602045ce8027159a23145078b91109e2aec0a38b53007203741b1807d0b52108c0db86f7029e1d4453b8a79025e1e4408881ae80732e646a7814700022e7455d8b9108763f347db8b651ece148c7938d3709e2383c117821d0a16393c31583fd043e179c2f58eeb159a23142058e25141e014c07d85ff09ee00e40698177065619140a787e714fe05640b386750d9a0b7442580e70d2e189c7a284c31dae1a72040cdc1045a19143f381590cea0b7442580e70d2e189c7a2810d108606cc03d866f09863b5c34e406d9732000c00081f517222d9479e8f67159a23147db8e4f1a6e13c4707822f0a1618ac14c840b1c4a2e7450785231f9a10ec10e8b951b7e01840a3822d16a60ff4322821f0fce179c0ac85eb0cea0b7442580e70d2e189c7a2810d1086353c28f8d65077a2d6c222825b00d901ee0008e0f1a6e2e4407d84f7024101be5cc81f5173a16e40de870b00d9014e5ce818f0b72163430d403f97262e6c00183f316c900be00183f316c900160018b910186193c1334001800200145cd82d5173900165ce8005173e00040618b65000607a422682e6800b00040618b650006155c133400180022e7c5b04001800600fc5ca849500a62e44424806f1736180c55383b5000210b42ab82f5173a2c9c50780050702))) (q (ReplayFast.packedGroup 6 0x142c315828f1e7a003c291821f07de02ec5ca8041050e03646e0823b05122e640fa81151dd63d9c712851109ba3edc0f5854b0c8a00ac02780070d3a3f3433a816b0035006600c80cf0cea011402b84c30d3a00ac2848d4e803701740224013803a000c08a8eeb1c9e00540068dd31c1e09ec285862b102602841478b99081601347b3843b1c4a2b3c00782f90d8e0ba42268b951b820f8479e8f270a46087c6a785090556191401580490d3a19d400d80570089003600e801517322b3c0018b9d141e2e4c026800d05f21b1c1748aaf172a056c011400d801e0074012800d173a2d94001844d17260fbc2918f3d022a3bac76b80a1017600545cc82991c9e3d9c28b8f2703ea383c1eb803307b2018427184dd00ce04b42238b951b7e1fac0a3806b0bb218ac40980cf007a3f3406a8491013a03e410a821b070e167c075400d802a2e6400e8b9d16ca2b3c00780030042051c17482f907de009c0308b93053202ec113800d0686000c00a8b99003a00942268b9d16ca2e4c08a8ed70142003c0108acf07de0ba417c80bb07b23bac01383731e4e0df400985231e7a393c7b381f51c1e03f42ec8d4f036208bc285862b1026033c01e8fcd0a6605cc01a80d500c600dc07c836701d100365cc81f5070e121404e800d028601a40e081cb05620d52013cb9d16ca000c567802105d20be422683911725008601280151c1e370411d822f0a1638945cc840b049a00745b28e4f0c5600841fe8eeb000607d45ca8019089a004c76b80271f9a00d40588b92804f00745b28e4f004a00547078dc1047608bc285862b102611340018b9900262e5400785231e7a3d9c7db802f0bce010c16e8675019e14bc793869d07c20f0c01c4021972a000c02c800f16ca1134001801d004a0bac2918f3d002a383c6e0823b045e142c7128b9908160934727862b058e2e547b38fb71dae004c1f78041007e0d4c071828f006a0c9c6a68fcd020600ac2a4802f0bce010c16e8675019e3c9c1f082bb03a900765ce82a3001d005624b8719159e2d9400e8b95002a11345ce8003001e2e4c05d88c5168217bc01483ef01620d5414b83db0d8e27ec224803a802b11340108b65062a1714437867d0006003c5c980bb118a2d0400e8b950e322b3c1f7801303ea2e7450785ef00be02ac200838b0c2e00c4113809700290086437835d001e2b3c12a841700421cb40138b9c80430e745ce401d803a238c00183ef11d20be45b2800f118a2e4c05d82270f96105c0ec8b9c803b00745ce40198042006418940399a9a040c015402f889e0a6c29185d480572e647128466801f2e74015800f172a2aec4008b9b16ca0dcc00183eb089a0be443a8b92803b2b34174401180060fac1b98051159a0ba2007c50d000600045cd83e10022145c143808900da0594226800300022e6c1f080110a2e0a1c04483f900822d940ea83730072030400e800f074e090c02980f1015e00ba036c44d000607ec5b2854680732e6c044851706e60fac01c4067816207c41aa405f8e1e29f450786a68077001405f8074802f2d945c98557000a0bec2cb811500be0022008c011002e00ea031c0290b8d005603181a28027004c00a837f031900260048004809b013400240638c4a0016002800280c30e041ac405f83f20d5202dc38106b100ce4fd89c507b10006019800080132d84004404f96c202a2023cb61072d01165b0806280872d8413c403d96c2055a01acb61078d00c65b0830280572d845cf401d96c20cf2007cb610c6900365b08504801300745cf8009172623142ab8065173212541f782f500820c8c10782bf16ca003414380bd042e02ec1f9859707b203645cd83810fe610340078acd01c22e740d481470056155c5b2859706fa003402082fb012211a40f8402b8f720d0c12c8387090a0274308824f04a201c401a8045007900765cf855700122d94006828700820fbc5c980bb07e6165c06c8b9b0fe6017c007400996ca00745cf855705ea0fbc006806706fa002421c848f09d611d42438b93018200c4158804700560f64085807280132e7400e8b99173e155c01983cf1e7a01bc2918ed70142393c7078dbf047608bc285862b069e019c1b98f27043e0e047b38eeb1026102c7128b9505ea283c21d80430e3a14cc2aa8fb7028e09dc2f38009028e2e642998a0f157623142ab806505ea0fbc4d2867f027e0e1c52d8b930ae6027430884d7017600b402a829d057e10fc37b848d08da0ca2004c66f0332033c00486750fce0b7434e82d30986015c1cc80e707da0b6c2cc83950ba203dc0b9806d052a2e4c17a80bb00aa0a74249404388762e5479e801d173201bc2918ed701422e7c72780331c1e36fc11d822f0a1618ac1a7806706e63c9c10f83810aae3d9c77588130816389403282f507de3f345c980bb00aa0f642068fb7028e179c2f5805b134a0e1c0308d4f013a1414081843f0c8a0da43f3869d009e130c16e80570085016e5ca81471f9a10ec5cf83731e4e148c2058f3d1b7e393c33780cf0cea0b7402d869d0fce1914116405b9f6e051c021866f00b5019e5cf855700cd01be5cf8557173618d41b9843708722d940c6401d972a2e7c2ab82f500be2e6c31a837316ca10dc21c801c80bf23145cf855700ca0bd41f78b650f962e4c05d859707b20e0402f838116822b3446282fb06aa) (q (ReplayFast.packedGroup 3 0x2e645a08065016a2e4c33d868d0c72007c02d8596800700045b283f3172500065c98b9d001a374c00e80151c4a2e64007800308762d9476b80011ece0fbc08a80a11c1e02ec775840b04f6393c285862b051e3cf42918013089a0044793821f1a9e1424322802b000e19d4022800b1086012c143804101b2003c2918f3d173207d47b383650d3a19d416e8045056a015c26187eb005a011a009c01d1dae00040098015001a10ec226800307de02ec0008b95001e148c79e8ed7022a3bac7278dd31c1e09ec285862b102602841478b9903ea3d9c1eb805507b20eb42068f27043e006476b80030142393c0008e0f04f6) (ReplayFast.packedGroup 1 0xa1a0004002800303ea0022002cb65000a04545c9400380062d945c981150009000e0018b9b173221bc2ab8005002e2b6c00481f7118a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000809000080084004000000000000010084020000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000809000080084004000000000000010084020000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000809000080084004000000000000010084020000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 86, 91, 100, 158, 170, 175, 187, 204, 207, 215, 231, 235, 251] 0x800088000809000080084004000000000000010084020000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
