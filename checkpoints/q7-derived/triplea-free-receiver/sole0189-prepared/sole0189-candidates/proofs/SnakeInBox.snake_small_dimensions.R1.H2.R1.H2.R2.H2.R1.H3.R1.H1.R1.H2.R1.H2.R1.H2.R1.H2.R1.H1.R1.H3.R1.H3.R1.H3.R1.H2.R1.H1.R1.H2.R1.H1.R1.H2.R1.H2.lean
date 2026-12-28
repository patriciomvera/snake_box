import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23644c859)) (.fork (leaf 0xfa1e43a855) (leaf 0xf35df258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x9a11406805)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc758730c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1ec3785f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7e8fb)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1762744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xdc5b1360)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1f21e43a869) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x16e25c49817) (leaf 0x13c848))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xd3da0246)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a464869)) (.fork (leaf 0x1922a444885) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbad6e238)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e4788e1)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xe75c7250)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 10 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 3 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13225c0c817)) (.fork (leaf 0x15229c52889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x2023e47b879)) (.fork (leaf 0x13225442815) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xce595242)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23c4748e7)) (.fork (leaf 0x12a23444885) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb55632c4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x13a26c4681d) (leaf 0x142854))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xe0dba24c)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c50861)) (.fork (leaf 0xfe1ec3583b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d232454889)) (.fork (leaf 0x15a2ac5288d) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1161fb)) (.fork (leaf 0x1b22644a889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd85a9248)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x19a2b44888d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf3)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e21c437869) (leaf 0xeddd4254)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 8 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(inc h 17 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ea1f43a835) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a29442825) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xcad8e240)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x133836))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x11519b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xdedb624c)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x116a2b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1762b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1422644b889) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xd5da4346)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c4688b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215424819) (leaf 0xbdd742e6)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xeadce252)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 7 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 16 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3746685d)) (.fork (leaf 0x106a0b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xa213424845)) (.fork (leaf 0x1d22a452829) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x2023e46c879)) (.fork (leaf 0x16e2644b893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xd1d9c244)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12e23c44887) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xb8569236)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc788c1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xe3dc024e)) (leaf 0x1b634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1c236450861)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12581a)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc3d8023c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e21c434831) (leaf 0xf0dda256)) (leaf 0x1f23846c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 5 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 18 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ea1e43a835) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a452885) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x120890)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe218428849) (leaf 0xb0d5a2b2)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x17626c4981b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdd5b3364)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a2ac5188b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1422644b895) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xd4da2342)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1922a44c889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbc571238)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x42004)) (.fork (leaf 0x1822844f899) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xe8dca252)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 10 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 16 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xe21a418829)) (.fork (leaf 0x15229c44829) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23d474879)) (.fork (leaf 0x13a25442815) (leaf 0x13b846))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x122894)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11b806)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xe1dbc24e)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1c237450861)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1c23745089d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x2023f47d87d)) (.fork (leaf 0x1b22844c819) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd95ab248)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x15a2344280d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xc1d7c23c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1c62cc538a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21b434831) (leaf 0x12b8a6)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 14 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1e43b857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3a06c0a813)) (.fork (leaf 0x16e2a453887) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x121892)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1de39c718a7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x10c611420))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xb3d60234)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xdfdb824c)) (leaf 0x1e2384688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a25446885)) (.fork (leaf 0x1762ac5182b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13225c44819) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219431825) (leaf 0x124898)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x19a23445885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xbed7623a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc3)) (.fork (leaf 0x1c22844c891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21bc36831) (leaf 0xec5d1254)) (leaf 0x1f23846c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 1 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 17 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1f21e43b875) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf21a42c849)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2644b887) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xd2d9e244)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1922a444887) (leaf 0x13583a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb9d6c2d6)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xe5dc4250)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f4708dd)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xdb5af35c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1a625449883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xc4d82302)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3205404805)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xf1ddc256)) (leaf 0x1c23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 9 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21d432835) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2a452885) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xc8589310)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x119882)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1762744d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xdcdb2362)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1b634c2d853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16e25c43817) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xd45a1340)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xbbd70238)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e4708c1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x129822)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 10 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc33857) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1c628c31823)) (.fork (leaf 0x15229c52829) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2744a885) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xcf597242)) (leaf 0x400608be1782c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411822042804) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea15429845) (leaf 0xb65652c8)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1422744a81d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12781e)) (leaf 0x1e238468851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c2374688a1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1422744c895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1b22844c889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd8daa248)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x19a27446885) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7f07e)) (.fork (leaf 0x1c629451883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e21c437831) (leaf 0xeedd63aa)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 1 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(prev h 17 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fa3846e8db)) (.fork (leaf 0x108175) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x19e23c2780f)) (.fork (leaf 0x15229c51827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a2644a885) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcbd90240)) (leaf 0x1171bf)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11a804)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xdf5b724c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1c237c6e8a1)) (.fork (leaf 0xfe1f43d83b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x15229444885)) (.fork (leaf 0x1d62b45582b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422644b819) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xd65a5348)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1962ac4788b) (leaf 0x11662526c))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11d88a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x60040)) (.fork (leaf 0x1c23045089d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x12a824)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 10 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc3a869) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x105145) (leaf 0xc216428849)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16e27c4c897) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xd259d244)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13222443885) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb8d6a2d2)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144858))) (.fork (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x128820)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1c234450861)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1a2334648c5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023f46e87d)) (.fork (leaf 0x3605009912c25044018) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xdadae24a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a625c4a893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc458123c)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2a04c02803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0xf15db256)) (leaf 0x1f23846c899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 9 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 12 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 5 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1d432835) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xb1d5c2b6)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x140850))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x12689c)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1d638c35863)) (.fork (leaf 0x1762b45588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b22644b895) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xd55a3344)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19226444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbcd722e2)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4e01c)) (.fork (leaf 0x1c23045089f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xe9dcc252)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 0 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 10 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 16 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023e4748d9)) (.fork (leaf 0x1aa2d44a885) (leaf 0x128649276))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xd0d9a244)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10f617268))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb7567236)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe24e)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c236468861)) (.fork (leaf 0xfa1ec3685d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd9dac248)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1c62cc558a3) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1e21c436831) (leaf 0xf05d9256)) (leaf 0x1b235464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 9 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 2 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 18 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1322540c815)) (.fork (leaf 0x16e2a453827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2644a885) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xcd593242)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb45612c0)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xe05b924c)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1c237c68861)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x19a31446885)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x110a1f)) (.fork (leaf 0x1422644a889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd7da8248)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xbfd7823a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x6604c)) (.fork (leaf 0x1c230450891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21bc34851) (leaf 0xecdd23a2)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 1 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f21e43b859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc21742884d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x16e2644b817) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x123816)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1e23a4648a9)) (.fork (leaf 0x19226444885) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11c808)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023f4788c1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5250)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x2023f47c8f5)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xdbdb035e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a626c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc6585308)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11221404805)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xf25dd3b8)) (leaf 0x1f236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 18 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x6a0940a805)) (.fork (leaf 0x15a2a452825) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a626c49883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc7d8830e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1ec3783f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x119802)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xdcdb224a)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1f21e43a859) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762bc568ab) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x16e27c4b817) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xd45a1246)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a454869)) (.fork (leaf 0x15222442809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbb56f238)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e4788c1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xe7dc8250)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 3 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1ee1e43b837) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22a4538a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1f23dc74879)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xced96242)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18a25446885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb5d642c6)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xe0dba372)) (leaf 0x1e234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1181fb)) (.fork (leaf 0x1b22644a819) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd85a9350)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x114a27)) (.fork (leaf 0x15a27446885) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7c078)) (.fork (leaf 0x1c62cc528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0xee5d5254)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 1 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 11 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 17 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x15e23c1780f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a25449885) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xcb58f240)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c718a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xb355f2bc)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1422744d88d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xdedb636a)) (leaf 0x1e2384688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1c237c6e8d9)) (.fork (leaf 0xfe1f43d85b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13225444885)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b22844c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd65a5246)) (leaf 0x1b232462849)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15626c4788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11d80a)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xeb5cf252)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 13 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 10 7 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 16 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fa3744e85d)) (.fork (leaf 0x108177) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x19231c24847)) (.fork (leaf 0x1d22a444829) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f23a46c879)) (.fork (leaf 0x13225c49817) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xd1d9c336)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14e25c47887) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xb85692d0)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc708c1)) (.fork (leaf 0x1ba2744681d) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xe45c124e)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x20238468861)) (.fork (leaf 0xfa1d43685d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc608bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023f47a87d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12589a)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223044010) (leaf 0x11d633270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc3d802fe)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1201c02803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1e21c428831) (leaf 0xf0dda3b2)) (leaf 0x1c236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(prev h 18 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2b452885) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13225449885) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc958b240)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea394718a5)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe218428811) (leaf 0xb155b2b4)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12681c)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xd55a3246)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15226444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4c018)) (.fork (leaf 0x1c22844f899) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xe95cb252)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 16 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xca13422805) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a453829) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d46c879)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd0599244)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239c648a9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11b886)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x143856))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2364688a1)) (.fork (leaf 0x1fa1f43d875) (leaf 0x104e02262))) (.fork (.fork (leaf 0xda17426845) (leaf 0x202384608a1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1b226444819) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd95ab354)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc257d23c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1c629c51883) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xe21b428831) (leaf 0xefdd8256)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 11 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 5 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 18 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1e43b837) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1a624c29813)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a2644a815) (leaf 0x124641274))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xccd92242)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb4561234)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ba2744d895) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdfdb836e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6c861)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x15a29446885)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1b22644b819) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xd75a7248)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a2744688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xbf57723a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x64048)) (.fork (leaf 0x1c230450899) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0xecdd2254)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 2 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(inc h 17 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf21dc34859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x19a32c2684b)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xd2d9e33a)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1f23c4748a9)) (.fork (leaf 0x15226444885) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xba56d2d8)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023f4788e1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xe5dc4386)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ce39471863)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x108609264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e4788e9)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4e89b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xdbdb024a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1161f5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11e635468))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc5d84306)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x9211404805)) (.fork (leaf 0x15a29451885) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xf1ddc3b6)) (leaf 0x1f236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 18 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10613f) (leaf 0xb21240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x120810)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d2394718c5)) (.fork (leaf 0xfe1dc3785f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb0559232)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1b62744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xdd5b324a)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23643c859)) (.fork (leaf 0x1762b4558a3) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c651278))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xd4da2246)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1922a448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c4708c1)) (.fork (leaf 0x14227c4e899) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x1298a2)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 0 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fa3846e89d)) (.fork (leaf 0xfe1dc33837) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x15229c14827)) (.fork (leaf 0x1d22a453889) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1aa2744a885) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x122814)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105209411821441004) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d662ca)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12789e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1c237468861)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x131832))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1c236450899)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14226444819) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa352)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x19a2b446885) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xe21b434851) (leaf 0x12b826)) (leaf 0x1f23846c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 1 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 11 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1e43b867) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121812)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1de39c718c7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11a884)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744d81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xdf5b736c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1c237c6e861)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x19231444885)) (.fork (leaf 0x1d62ec578ab) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b22644b889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x124818)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15a23445885) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc216424819) (leaf 0xbe57523a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x43)) (.fork (leaf 0x1822844c891) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x12a8a4)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fe3846f8db)) (.fork (leaf 0xf21dc3a859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x107145) (leaf 0xe21a428849)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x16e2644b887) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xd259d338)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d2394648a9)) (.fork (leaf 0x15226444887) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb956b2d4)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8))) (.fork (.fork (leaf 0x10616d) (leaf 0xe55c3250)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x20238450861)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23a46c8c9)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xdb5af24a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x11de34466))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4581300)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10a20c02803)) (.fork (leaf 0x15229451885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xf15db3b4)) (leaf 0x1f23846c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 15 2 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1f636c698cb)) (.fork (leaf 0xfa1d42a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x12223c0880f)) (.fork (leaf 0x1ca2b452885) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a25449885) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xca58d240)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb255d2b8)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xde5b524c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1151df)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1f23a43c869)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13225c4a819) (leaf 0x12d653278))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xd5da4246)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d638c658ab)) (.fork (leaf 0x1922a444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5602c)) (.fork (leaf 0x1422744c891) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xea5cd252)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 13 2 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 16 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3746689d)) (.fork (leaf 0x105177) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x18a15422805) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x15229444829) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e474879)) (.fork (leaf 0x13225c49887) (leaf 0x128649490))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd159b244)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb7d68236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x13a2544681d) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xe35bf24e)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2023846c861)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x105603404))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xd9dac356)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc357f2fc)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xe21a428831) (leaf 0xf05d93b0)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 11 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 18 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2a453827) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a885) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xcdd94242)) (leaf 0x20230450841)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb4d622c2)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe05b9370)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x2023846f861)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1b23244c889)) (.fork (leaf 0x1131ab) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1141fb)) (.fork (leaf 0x1b22844c895) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd7da834e)) (leaf 0x3a06c0d019231862088)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15a2744888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf216424819) (leaf 0xc057923a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x73)) (.fork (leaf 0x1c629c528a3) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xe21bc34831) (leaf 0xed5d3254)) (leaf 0x1b235c64899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 11 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 17 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xf21d434859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xe21b42884d)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ae2644b817) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x123896)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1f23a4648a9)) (.fork (leaf 0x13222442809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11c888)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f4708c1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14585a))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xe6dc6250)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7c8f7)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x13a26c4981b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xdc5b124a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a625c49883) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc6d8630a)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3a05406805)) (.fork (leaf 0x15a2a452885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12c828)) (leaf 0x1b23244c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 15 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x288c5b940c381862da212dcb8d04b72e2c12dcb2704b7287c594401184b200460088b3684b3096412dc2551641096612c825b848a2c4212cc24904b30964580400d84860032124c2430493092457742438486096e0ff8ada8487090c12dc1fb04b708fc12dcac504b72b1c12dcabd04b72afc12dcaaf04b72a6c12dca9504b727f454b400d801a096e124825b84b2096e008825b84aa096e122825b9712096e061825b96d2096e5c3825b96e6096e5b8825b95de096e580825b9622096e590825b966e096e5a8825b9662096e599825b964e096e594825b963e096e587825b95fe096e576825b95ca096e573825b81da096e2cc89cc81870044061c243018707fc061c24901870964061c24501870954061c01b0187030c12dc24104b72cd412dcac504b72d3c12dcadb04b72dac12dcaef04b72d2c12dcb0104b72cc412dcb1116410046008825b84aa2c8a008c01104b70914589401184b200460088b0284b3092412cc25915e50926124825b83fe2b72124c24304930924565424383f6090e1218ab083f72aa40fdc1fb155509065ac8240801b003412dc25504b7091412dc01104b7096412dc1ff04b7092412dcb6d04b72dbc12dcb5904b7006c12dcb4f04b7030c12dcb3504b72c8c12dcb1304b72c0c12dcaf304b72b7412dcac904832af4120ca09157d030e5ac80c3964e030e50e8b2880372d6400dcb3d0037288459f400d8036003612c800d8022003612a800d848a00360ff800d848600365a9800d96aa003659e800d967e0036120800d95ba0036579800d96060036589800d9646003659a800d966e0036593800d96420036588800d96020036577800d95b6003600680c39562030e56280c3957a030a006caa9001b00345554241849209061218241959209065658241957e0906558824181d62aaa00dc2410037095400dc2450037004400dc259003707fc00dc2490037090c00dc23f00372ce400dcb3b00372c9c00dcb2300372c4c00dcb0300372bc400dcaf300372b9400dcadd00372b2400dcacb00372af400dcab30037006c12dca95153509660ff825984b22b7a0ffcad303ff07fc56a424184aa09061208b2484ab2c5c12ac00316310906122824184822c52122cb07048b08045844241802209061208b048023098c008c25900232bd4008caf700232b94008cadf00232b4c008c01115a90906120824584c62be2120c24504830904571424584aa09161228ad084ab096c12ac2551575096e132825b84b62a9a132ce7104cb39bc54942638482098e12c8ae084830914120c241159d091612a8245848a2ae212ac25b04ab0954552425b9cde096e7368a9084b3090412cc24915990906122824184822ada122c255048b091455142559cda09567358a8e84930904124c24315690906122824184822a82122ce6b048b39a454642438482090e11f8a9e848339a4120ce67151508fe733823f9cca2a2211dc23b1c5908f6715823b93be38a2005c00b1a2908e60058d12846f002c68842358016343a119c00b1a1908c6685800b93ae3422004c00900172934005422f801208be525800a800f0024003ca49001500160028007948a001a110c0050443290c003421b800a086e5208006841f0024107ca250015000e00280039436001a000c0010007285400142078002081e5098002840b0004102ca11000508060008201941e000a0ffc00103ff282c00141fb800207ee502800283f327840fcc9d913e107de4ef81f793ae27ba0f9c9d903e727844f641e593ae07964ef89ea83c3233c00541df919a002a0e6c8cb00150716464800a8387231c00541b9918a002a0dbc89f001506d644e800a8367226400541b1912e002a0d7c895001506b6447800a834f222c00541a39112002a0cfc8850015063e005818f910600220c6c00b031b2204004418b8016062e43f8008830f002c0c3c87d00110616005818590f600220c1c811000d0606406800682ff2024003417d9006001a0bdc7cb000d05863e4800682bf1f1c00341598f8a001a0abc7c1000d054e3de8006829f1ed40034149800e05263d88004828b001c0a2c7af0009050e00381438f5a001209fc007027f1eac002413b800e04ee3d480048273001c09cc7a7000904de2f7800a825b17b4005412b8bd2002a090c5e70015045e2f1800a8227178400541118bbe002a087c505000d0436281800682171404003410989fe001a083c4fd000d041627d8006820713e4003410189ee001a07ac4f1000503c6268800281d712c400140e98746002206dc39d0011035e1cb8008819b0dd400440c586d60022060c35f001102fe1ac8008817b002405ec355001502ee17a800481670bcc00240ad85e20012051c2ef00090286176800481130bac002408185d2001203fc2e7000901f6172800480f70aec00240798572001203bc2b5000901d6159800480e70ac40024071855e0012036c2ad000901ae154800480d30a8c0024067853e001202ec29b0009016e002805b8532001a02bc00500af0a5c0034055800a015614a800680a70014029c293000d014600280518522001a027c005009f0a3c003404b821a0022023c10b001101060408004806f01fc002403380fa0012018c07b000900be03c8004805301dc002402180ea001200cc0730009005e03880048023014c000400f80a20002006c0310001) (q (ReplayFast.packedGroup 6 0x12be4cd89e4895b10e4240c09f1391037e4e680df8116037e06f80f88407080c24044a98bfe12a6260863484ef277413bc27104ef280413b44a78de6129e37d84a793a6129e0b689d086870ecc1a1c3430cc5128e18e84a386420792250c6c713a1126e10b8728893311dc24cc3a5088f111c24cc0b701951256043819689231324248c8bf0c690d561c5835586aa276a232c0dd08cb038c0f2412f8f2e04be45188e4825304bc094c12903ed111e22384658192119650b8464891705b40cc44878ec2121e3b389e8840707f4101c6f513a507d60fa82038406121e4ea84818dfa274223bc0ab08ef0214069447593aa11d60f6820c88e7082c4ea446f939211be257846f94ae129a211c42308df244c4e8426d84da2772236c2db13c504d609a81f688d316f44e6446785a60792232c09903c9118e4a4846388ca2792230c02508c327ec016442386b2108e21189e2804b2724012c019004b00cc01240fd81fa273222fc05d0885115e2ea89cc889b1e7c4ee44478196111e4fc80ce837b06f44e841db83b6274a221c9dd088708a41364441897618d221fc9dd087f09fc21ec21d04d910ee4e6843b8b7610ee52c85b8887303cc4e64437807a032221ac1ed086b078c21ac1ef086b279421ac9d3086b251c4cf443393ca10ce4a384338de610ce4d4899e8497092c4ed4431939a10c62dd843194c616f2217c8d7085f234c0fc41bb83762742216c8dd085b23840fc43658c260d92215c9cf085713ac331442993aa10a64e38720884f1754108442583d2084220ac8d9082b23540fc42e38ffa0b8e17189da8527278c149c9ad0525104e4d684139382104e4f2841387820ff2013c9c9004f2804013c02713910fae1f58dae87cf0f9c6fe440b87d636c2200c3eb1b650ffe1f38dfe87e727341f9c81707db160c2dc43eb9b560fae1108dac87cf37e41f3c22f1bf50e063278380873f0e7c6e143e5873e37121f1c39f1b8d0ca66e98329865237521e6ce17079b0f3470c43dd93c60f5e47583d791da06420abc9cd02af16d40abc5b902af055c1ebc10103e50d9e003836687830f041ebc3b903ed0f5637289d2838307044e843d384360f4e20082a68797198c4e743c988060642129c25313b5036e4f280db892a036e06d83c9878207da128c8bf04a3230c128c25113b50f1e4ea83c78ba21c821dfc3fd077f28a41fc43b785060d2a1dac9d5076b17541dac9c50e410946140825184a2276a1d6c663139d093e12789da858b0b44162c2c503c90e9616683a5858207921d1c9d5074726bc1d1c6fb0e510e864f188ea82671874099c13313a10e7e6df839f800a37021cec5f70c7d0e6e0f682168733082c4ea40db892a036e06d8498872f206c1cbc82b03e50e264ce89e48703191c0fc43798ff60de6400837993b60de6144834686ef005c1bbc37306ef01a41a3437589ca1dd201ec03d06eb130c4e4437386920dce1a3837380ee0dce03e81e486e30d341b7ca3d06910db61fd836d947e0fda1b5c94306d7234c4cf4369906e07ca1b2c61b03f10d8e04889cc86c31504362435f928a26721aec8a906bb22d40fc435b83c60d6e0fe829486b3242c1acc90306b327441acc42b13c90d5e048819086ab0e341aac38f06ab132431a4353861e0d4e1848353939a0d0e27589dc867b00e419cc09701910cd630083358be607e2199c30b06950cc62ea8331939a0cc60318331811e03ca196c457065b255c4f2432b8fee0cae3fa832b8fe20cae064832b8092276a188c49b13c90c3611781f685eb12644f242f38e422752178ce631ce5099e1338d8a85df099c6c442ed84ce361a175c2671b09030e0618c5685d3030c62a42e78186314a172c0c318a10b860618c4e85b3030c626400d801a2f9212dc25b17a10b0e12d8bce8577096c5e642b984b62f2a15bc25b179108161028bb0856b08145d742b3840a2eb2158c20517550abe1028ba8802300445cf42ad80222e7212cc25917010aae12c8b7e849309245a442a984922d1a04dc09b16590a9604d8b2a84ab095458e42a384aa2c6a122c24516190a861228b0a8487090c57e426584ca2baa14fc26515d107fe0ff8ad8853b07fc56b41fb83f62aba14dc1fb155908fe11f8a9c853308fc54d42979cca2a1a14ac72913a900b601689c8837f06fc4e84293920224da148c21113a901ae1a3806b80d60d2a147c0b7051f0244147c2c7019d0a2e30a828b8c3e07e213ec9db04fb087413ec27f049509ee10e824a84f323ac13cc8ed032d09d64a3897c84df0efc137c3c703ed09ae048819684cf3604133c0011b05030e62480c3840e312a008c25900232e14008c01101850966124825984b2099a008c259002300445a84249813609261248b2e84b3092412cc2591665026e593809b9652025604a809b939a026e294809b81362722133cb4d04cf2d94133cb6704cf006c5a342498492099e12a8b1e84930924133c245161d0926121824984922bfa121c2650487090c576426595ca0996573806580ca09964e6826589da273a032c06504cb2724132c4e9139d003612d800d801a2f4a12dcbc504b7083c5e3400d801a096e5da8bc2801b0814006c00d176508165d28205840a2e9a006c00d04b7096412dc01104b72e8412dcba304b72e2c12dcb8d04b7096c132cb3104cb2d44132c0c304cb2e0c131cb7104c7) (ReplayFast.packedGroup 6 0x81600d8b4283f707ec102c23f040b0a5c102ca85040b2a0c102c299040b2a54102c9f7152d0046102801180220ab615582ad96e60ab65b882ad855a14a65c5852994462e32292c5250a53274c294c5290a572754295cce30a5707ac67045258a4a14ae4f2852b99c614ae3868ce08a53338c294c20319c11496671852583ea3382291cda10a47086c6d145218a42148e4e685239b96148e1898dc88a43372c290c8331b91147e6f8851f800e37ca28ece030a3b0e3c700451b9c12146e0048e0a8a173924285ce4b0a17142c286c95113a5142e725850b88c63922283ce2f0a0f141c285c9e30811141e71788ec8a0738dc281ce390a07140c211c42313c9140e28185078a16278a263c16d032d12fe45f84a886ff0c3c1bfc31312f90cfe0fb833f87820cfe1bf83f681e705d40c940ed87820c42033c9cd00cf03dc033c0f300cf2864033c34700cf0d2c033c06b00cf019c076c0ad03c902661468099850602661448099813203b628389c881330264076c0ed067f12fc19fc9e3067f0a0c19fc9dd067f077c19fc501067f273419fc09f07ad03b6076833f867e131e263850d939a143604f850d824e1436079850d80ca0eb226dcd1709b71cd468c44c783c2131e14684c78506131e4e784c793ba131e27584c7905e12ca25fc977097d12e62fe863481db015c076c09901db278c47640578132015e4f180578512015e4ed80578506015e4ee8057851a015e2588057838a015e0f0805783be015e076805780ae12e625f84b9898e12e64e684b9862612e61a684b989b612e605684b98a0e12e64e484b9813e12e607984b9939e12e603284b98c9e12e63bd84b993a612e639a84b98a1a12e639784b989fa12e64e884b9894612e60f284b9864612e2286c09f0a1b05b40cb450793b6141e0f085078a22273a263c507097f0a0c25fc9dd097f0a3425fc1e1097f077c25fc4b3097f12fc263c97d098f0194263c9c9098f273c263c4eb098f0d4c263c4c71399141e1418507905e277202bc28300af277402bc50700af20bc02bc9cd00af0c4c02bc0570a1b274c286c64f139d015e02d805780ae143602984d88a0f0a0c283c9dd0a0f0a34283c1e10a0f077c283c4b30a0f12fc283c97d0a0f0194283c9c90a0f0234283c9cf0a0f13ac283c3530a0f03cc4e640ed813203b64f188ea813312c404cc1df0133141c04cc50d0133273404cc09901db25f4076c31301db03b41a645138d8a2742076c9cd01db077c076c97d01db0c4c076c40901db0a0c076c9dd01db20a4076c28901db276c076c28d01db0714076c1e101db136c076c51301db0194076c0ed0a371dec28dc9cf0a371cd428dc64f0a370a9c28dc9d30a37119428dc3230a370c8428dc0750a3712d428dc91b0891144e0f08513851a144e14185138512144e4ed8513939a144e0ef851392fa144e18985138872144e4e785138a22144e04f89c88a232774288c7330a23139c3bd409983c20266146809985060266144809993b602662868099939a0266187809989b602662838099896202661a6809993ba02660e2809983be02664e780998c9e02661e9809993a602663bd809981ba026639980998e6a02664e4809981321446232851189461446191851180ee144603a851193ca144625a8511895e1446537851193a214460fe851182da06f21e9c9cd07a701941e9c4e707a710e41e9c08f13910266182809981320f4a286c1e10a1b0a0c286c28d0a1b2774286c9cf0a1b13ac286c82f0965141e1658507867e141e15f85078512141e4ed85078506141e146850783c2141e283850d939a14364e7850d8c9e14364e9850d88ca136a285ce370a17107471c45078506141e4ee85078a0e142e27589ce8a0f0a0c283c9dd0a0f0a34283c1e10a0f20bc25944db939a136e4ee84db81ee136e07c84db80ca136e4ff84da8a0b396c72e45039c6e140e1ac8e388a0320bc4be41dd83ba274a226c03703c90a16142844c89ff064427fc19b09ff103c27fc17103c913f605382a687272f9c1c9c61d17d10e3e1c78393872613f64f184fd9182276a27dc9dd09f71de427dca750eed0bee17d84fb860e079227cc32309ad13de16b84f780920322252c4a5139113d60f484f583c613d60f584f593ca13d64e884f592021392278c2d513c513be0ff826489db05dc0c944e993c613a616d844889cb267c4f244df85aa0d1a26ecd1709bb1d1c68c44db8ef6136e39989c889b3273426cc46509b3079426cc08b01f1135e15e834889ab0d2c26ac34709ab0b2425144bf897e12ca261c2890987130c1a341d793a6075e23281d783ca075e0bb81d689a7022c269c0a5094513464e684d18872134607b84d1814a1192266c531099b14ec0f944b183be12c643b84b190d212c6258897c8997018c263c09f0871130e15e84c38592119225ac9a113c912c64e784b183c212c643484b190ea12c625a84b1896612c618484b18962130e19884c39392130e2ff866289630714258c8770963077c258c8610963273c258c64f0963274c258c9d5096312c410844b5896a273a25fc9dd097f29743be44b580ca12d61a984b5896a12fe4e684bf8872024225cc9e5097324044d044b58baa12d64ea84b590c212d643b84b5838a12d60ef84b5939e12d632784b593a612d625884b584222752259c77913b912c60f484b183d6))) (q (ReplayFast.packedGroup 6 0xa8a28ecc4305450a8661f82a0853f30ec14f429d8a3a0a7214dcc370539090e121829a8a3b30e4121c2431835146e60f824384863002283cc050487090c5f5450397de090e1218bd889df090c5ee42c3977e0b0a15dcbbd05750ae627782b884ab2ee415c424384860952277c24317750ad65cd82b488172e6415a42b3972a0aca158c40b056109165c882b084870914121440b972609161228b74849309145bc41ff849207fa122c24516b510065af8245848a2d021ffc245168907ee0fd84ee85e33984178429795060a5a1f5ca85052d08ee11d8574847b08f4281423b847615da11ec23d0a0d0f9e1f3859087cb0f9428d43e787ce16521f2c3e50a390f9e1f583fe87cb0f941f343eb9bde165a1f2cded0a3d0f8e1f18598873f0e7c2cd42e985d214821f1c40107c50e7e1f583e485d30ba41cf4401880236f21f5c3eb1b750ba61748db88803149420043eb8a46102a174c2e907d514966cf859c8a4736742d042e99b36148a118ccf304610b9e2d4858c85cb16ac2d142e18b5a169216cc5cd0b8d0ade2eb8524855f1714157ccbd0b910a9664a85dc8187030c2c742a385d21702150c2e70b850a7e17285e2853b0b842f2429b8bce0a6e61a82d884ab2edc15b4243971e0aba04dc2430135091612282a48487090c12a424585360a8a121c24304890a6e150829b95f60a6e14f829b95820a7214bc29b052f0a5c54c450d88c6143230ace5f0c2b3984178449b8936084a1cec049073913f61d9861487a713ac1e9421b843613f2256c4eb095907ae0f481ea8acf13242b342a985522732156c2ad1399009e013802c874f00241d341d983b2274a335c6e913a519a639389d48ccf19ac4e746658cd2273a32fc665139d197633389ce8caf1c944ea46538e462752324c6e113a5191e37189d284e709cc4ee424d849a276a222c44513c519164cc89e48b7716ec4e646418d82274231dc93713c518e637389d28c671b244e846318d8e2742316c6c313a116de2db89cc8c571ddc4ee45f1841e17c2314c2210fa9189e3ac89da892f125c4f244938926279224ec49d13c908063ae89da80df0804037420d841a275210ac21513a9084e10989d48897112c4f1462584162752108c21113a916e62dc89cc8b6b16d44e644ab8956272207bc0f7139903e607c89cc81f703ec4e6427184e22772153c21b054d00ae01589c88047008c4e444f3840213ca310c75713b5187e3aa89da8c3b05cc30ec68513a104ae4e9812b824204ae09586e68c2b0c2423d460d8eea2772304c0970c1300ec06446078f422392196c463065b0cb44e945f9916e17e645581f88bef02ac2fbc0b703c917d64ed85f585be09ee140827b807609ea2f7c1e30bdf07b42f7c9d30bdf251c4f240a180fa0286050827687bf278c1efc9e507bf106c1efc31107bf0f7c22545ed83c617b60f685ed93a617b613a89e48847278c211c41b08910d661b2863c840f0d642114163840e058a2f5c3090bd30a0c1a341fb83f62b0a2f3cc5918b5179662c8c5c8bc7316462f45e1995632ba2efccab196117766558cac8baf334c66b45cd99a633622e4ccd319a914962928ce68b8f149467445c58a4a3392291c5231b4914862908dcc8a3f147c6fa451d8a3a381228dc51b1c19141e2838e328a07140c71d450b8a1639322e1cc5918c1170662c8c628b7b32ac65945b1995632d22d7ccab196d16b66698cda8b57334c66e45a999a6337a2d2c52519d5168e2928cec8b43148c6d3459d8a4636a22cdc5211b9d16662908dd08b2f147c6fb45958a3a381a2c8c51b1c1d163e62c8c648b1b149467745798a16393a008c01117c515de2838e348aeb140c71e400d801a2ff22b9c6550ae7192c0fc4571822a15c608e81f6883b0a0c1a843d180f60f4603680ce86b310741acc35913c50e7601d839d809a0e761ce89c8879f0f3c1e8c3d103ed15be0c8841082bf02940cb415993ca05660ac815f82be2672224c44913c515b6135856d812215b60d080ce8acf13042b3c4cf0acf27242b3c08f0191157e31b855f822218d22aec44513c5156e45d86348a7f273c29fc2990a7f199c29fc1130a7d12b64e684ad80ca12b627384ac8aab02542aa4557920227922aac69b0aab049c0c84553836607e22a8c09d03c9153e45d854f91860fd2079c11901e507ae0f181eb83d6153e4f2854f93a2153e480899c8a9b18d42a6c63f0a9b22a42a6c12103f1152649386348a8b0d9431f45438b060f5229fc1c503f114ee4f2853b88aa274a082c10507a914e64e785398bfe14e627182988a6f02440644535879214d602581968a67022c0f2452f805e0792296c57d0a5b160c0f9452b8e0a2742294c0650a53138c294c4eb0a5310fc4e441ef83de14a638789d0872b278c1cac3950889097e301825f8bfa064212bc9dd04af0bfc12bc27704af095c12fc25f13cd0ab604082ad817603ea154c07d055302b407d42998cc6273a132c9cf04cb191c33540e78a32133206fc9cd01bf037c073c0f901cf039c0f2425b85ae0322120c16d048305e4120c9d10483240411fc3650d8d08160c88205833208160438205894e081625189e483ff07fc5b0400d801a004612d8011802208165da8bc083ff07fc102c01b040b0aa45b141ff848207fe0fd81ff958607fe0ff820584ca08161218205848a081612a82058136) (q (ReplayFast.packedGroup 6 0x14b4323410b93a2042e4f1810b91d6042e474810b91ce042e476810b93ca042e0f7810b9202042e360810b928e042e4a1810b928a042e4e9810b86ca042e120810b8c62042e320810b84f2042e0cc810b821619b604b866d8c0619b60f9866d939219b60b0866d89c619b631d866d8cbe19b6454866c8d83278c360c97d0d831404360c8270d832774360c2830d830d1c35fc2e30d7f0b5c35fc6b30c7517b64ea85ed93c617b647385ed91da17b62f785ed83c617b60f685ed93a617b64f285ed8bda1afe28086bf904e1afe4ee86bf85061afe1a386bf85c61afe16b86bf8a721afe4ed86bf93921afe2e686bf812e1afe12f85c88d7b278c35ec8ed0d7b273435ec0910d7b10e435ec25f0d7b019414c46bb85062772096c12d0c611ae61c086468d6f0d9435ac9070c611ace45f89da8d5f07bc4f246ad86ca1a52130cd5904c309846ab42d185a20a9a293c50f0a4f149c0f9468b93a61a2e296868b83e61a2e345866a8d5701d40de46a993ca1aa61ea86a98c8e1aa609685e086731a5419cc6370673272419cc03d06711a964f286a58afa1a96352852c8d4f1a940f9460d8e661832352c1350d4b23fc1c446a383ca1a8e2fb86a382e206f2350c7d90d431f9c296469f82e61a7e0b686488d3705cc34dc16d07a91a264e6868983e61a2629686898a1e11a21b0c68906c10f0e4f283c383d2274a1ddc3c307770eec0fb4699819e1a6650380d28aff14b42bfc9d30aff07cc2bfc16d0aff15fc0ed45878b0e1a662bf81f28d2b18f434aca550c6d1a4e14f8c708d231904348c10b0c61087e68b821f843e3462347c9d10d1f060c347c9430d1f07cc347c3650d1f041c31645e3917e178a346c0971391196e4e6865b88ca03e230fc28d0c3d196632d86598cb207e2153c219054d1a1e4e6868789c61a1e28a85b48d0b3064342c573182d0da61c889da82632fa4098c13117cd04d641d8368826704cc09a4677851219da33fc8bf0cff178c2a7467d8b6a19f62aa82988b93199c2e4c2650b9119ee4f1867b915219ee31d867b836a18f2072cb7301cb03945b8443d887a27720c9c5ff0327180c0c9c9c90327027c0c94117822e19ee08986388223045c088c1110c6119e648085128cef0a3433bc2830cef187c4ee4675939e19d6327865c894b1ccc252461f93b6187e25e861f8e66187a339c4ad053119c61c783f68bbf17742efc2890bbf028c2efc3470bbf01ac2ef44a5812a129604f84a4826f04dc0fc466d825a07e22e6c5cd13c5198e1bd8663870607da2f3ce190bcf10b470b45e589ce198a2f0c1f90bc310bc2f045e38512276a2f0c8fd09c916f642485bc8bbf0b240f245dd869a177651a834a8baf08941b345cd91fa1736453863a8b93193c0fc45bd908e07ca2bac9cd0aeb0c3c2bac28900cd14ee05181e48a4734ec291cd370a47171c291cd4f0a47352c291cd650a473584291c5a30a471684291cd950a47364c291c5c90a4716c4291cde50b55148637685218df614ea22dc45108b7116c28fc9e50a3f1bcc4e9451b8506019a26fc28909bd141e21084488a0735146af44ef9a8a356a200cd1d1a590ade68e8d3284870adc12142af855e090a1bccc7d0ae90a9663e82a485370a6c63642b99806307212acbdb17d909165ed8bf28467091412a42318a4608c6118823384660ade15b829d8a420a7628f829d8a360a7614e82b98a0e0ae628181fb89de07ee20081fb83f60ae2158c7f506f107ee12482b0813707ec04d41ff83f607fa2cdc1fb0b79148e0fd859a846307ec118423383f608ca15bc1fb056d14860fd85228a3f07ec290451b83f6147a14ec1fb0539141e0fd851a8a0707ec28344ef83f6140a200c1fb09dd0ae60fd82b8856307ec15843ff83f60ffa12cc1fb080109260fd824883ff07fc12c45bd83fe2dea1ffc3ff16ed10062008b768137026c5bb4249813609222bcc5791ca916b62d68e548477387411d43e787ce38522d5c5ab1c290f8e1f185bc8b5316a42de45c987c63772133cd6b04cd16966b585a48b8f35a42d245c59a7e354a2e1cd3d1aa5165669f8d548017002c69342e78b2a0b9a2ccc5950b31170663b8c8c881731dc64740c3985e030a006c00d18290ad60068c1285570aac15a425984b2102a1ffc3ff16b9026e04d8b5c8803026c20045af9cb2397214bca97052d0fae54b83ea87cb0f94709439f873e16ba2dec39f1bbd16c61cf8dd885d30ba46eb45af85d2376a04dc09b168507fe04d81fe87ff026c1ff45799c8e15e22d6ce450af1142e721850a8477389411d423d9c4608f21f3cdeb07cd16ae6f483e687c736641f145a99b2e0f8a133cd7f04cd16966be826685df35ec17745a39af20bba176cd7705d916866ba82ec85d735cc175459d9ae20baa2cdc59b1a5d08c61188d1e8b3708c468d400b9a0a002a11ccd01047108de67e8236846b33e411a42338b3608ca121ccf5046508c612182308b37090c67b42e799a20b9a2cccccf05cd0b9666582e485c3331c17042d9998a0b622cbccc305b10ade2cb82b6855f32fc15b424384860aba2cbc2431981165665485ae8b2332942d8458f994616c22c6cca10b7915de64f85bc8aeb32742ef45259936177a291c5230bc10a9664b85e08487090c15245239932090e1218c7a8a4331fc121c24318d5147e1218c6e8187311c06142a3988a) (ReplayFast.packedGroup 6 0x5fc0f944e9881213a610384e9923613a23afc1790ebf05b43afc4a70ebf27443aec9010ebb1334289475b91da1d6e20489e282471844091c123139115760fa855d93ca157637d855d8de615764e8855d86b6274a0d4c38b0ab9033e0d480ce8e1b1c343adc6f304191d664e687598a5a16ea3abc09101f10ad614182b48c9b19343abc64313d11d560318755863610e238fc0650e3f139c38fc71f08711d4e229847a8e9b27943a6c9010c8919264e986498c8e192653686488baf0e142eb461d8b3a187617584ef8d8e13ba15ac38d07e90aae40e8263929e25f20bcc17904c718744e9400d8022003615a800d97fe0036006826397ce098e5138be883ff01340ffc1ff04c72e34131cb8b04c7098c15546c79ada1b1e3638d6e8d9b36d4366c2dd1b6d004600884cf97aa133e3018bd6809b2afc026c04d099f276c267c4cf1579013655f804d809a2af2006cbf900190aae2cd82aa843f087c366c6cd13b5190632089d28e9712ec3a3c5ff0c691d16379872c837b05c40de474185021d063a089dc890317fc240c48104bd1d0e68b8743844e3462112c22506cf04941b3474180c610f2007c439001f003c07c41bd815606f239fc6ed0e591cf6032873d88721cf621e85ec8d9f1b3c222473b81921cee069873b80e21cee01881e481db03b44f24739813e064212ec9dd04bb079412ec6a104bb0974138473793921cde10e80228e6b09fc39ac30b068d17a618585e88e630a241fa472f87f21cbe51b83fa8e571fe4395c7f30e571114395c38b13b517862f089e48e53191c394c10f0c711c9e10783c08e4b274c392c3810c710b8e17180c882e705cc392c697032d1c8e2ff89c88e3f0c6c4ee454f8502153a357c1f50d5d1c7608c871982de065238bc9e30e2b241c31d410993aa0426084871582ce18921cac2df0729182e271860b8c160a62373c6e70c791c4e4f2871388361c4e0b780ec8e23239c388c24104f10d6648d8630821304241acc2db06b104ae2f7812b83c604aa1acc3590e230424388c9cf0e231024388c70b0e231a34388c6c30c691c2e1c7870b917e1572384cd8f0e130a346c6435982120d661ac8709939a1c264ed870985be1c2629c87098c1227221bbc377019517d64ed85f5871617d2378c82f0de31bc44ee47079a561c1e5198d28845b345c116c22d1a311c0e29685b68d1b00f4346c4c10d1b1a34064470193aa1bfe0f682108dfb078c108458596e616162c28b708d27165c349cc210d271a4c29246f597d21bd60048be68d271a4c64043a784ba0e9a378c27f0ddd1b8e0c886e3888a1b8e30186e28257154c095c12b0de310d4378c1b503f11bbe36286ef904e0d1a05ccb3d017302e459f46c79ab21b1e51d8d5686b31b1c1ac46eb82360642306c9dd0c1b139c30646cd9a2e1b3639e8d18849f0934127ca31049d1b2602486c8835f12bc0d7c1af071110de5f4843785162f9a1acc9d506b304241acc09106b31b341acc9cf06b317f41acc29906b316cc1acc97d06b323d41acc21106b317bc1acc63306b327441acc359086f0d9421bc9db086f18fc21bc2df086d16ce03285b38d8a16ca374c60913b50d661ac86e986ca1b9e530863e8dc70e3c31a42a7880e0a9a366c0910d9b1b34371c1090dc71024371c2db0dc51b9623286d88dab273c36ac6c10dab0a6436ac42b0dab03f436ac6d509591b8e0c886e38c061b8e06486e38aba1b8e01e86e3871e18d2301c603139d1b8636086e1853216ce2d984388dbb10e436eca2301fd1b6e07e86db88721b6e01b86a08db303f436cca0d01f11b56044844c8d9f0b7c4ed46cd81221b3608486cd91da1b3649486cd939e1b3636186cd8c6a1b3601e86cd85b60322365c4c10d9700f4365c9db0d930b7c06446a185fe1a8618b81e48c672534319c9430785154e09585528213042410845418d86273a0f7c5f7019d058659e81618a822cfa085c9cd02171a8421d410993c60426085810983de0426474810991ce0426476810993aa04260f4810993a604260f6810993a204260fa81098d8a04264e781098d8604264be8109929a04264a7810986ca04260b08109920e04264848109870204260fc810983e6042634081098be2042608486328d8f2754363c167073118364ee860d8f2a1832362c8330d8b20c4362c9cd06270c2c4ee41ef93aa07be4f281ef83de0c4e085831393c60c4e18986c590661b1647386c58a721b164be86c593921b1612086c5812e09e21b0c17109290c4e4f1831393ca0c4e4ea831383de0c4e4e6831381220c4e473831384f20c4e1208313862625f2120c9470483250c120c24113a504ce1b089d080130a2c004c00902650a1e08f828782360a1e2f6829880df0124037c2c5019101161438045808a01ba361c5ff0d871a3412f46c180ca0a6235ec3350c79042e08582108d172734345c0950d17025c345c5b50bdb138c4e4410b93aa042e4f1810b91d2042e473810b939e042e35e810b8bda042e4e8810b82161a2e0fa868b83d21a2e4e9868b8d821a2e4a7868b929a1a2e0b0868b920e1a2e48486418702190634581f882c327440b0c36502c3278c0b0c63102c319040b0c68302c31a040b0c1f302c307e40b0c1610d8722a431d46c193a61b064f186c192fa1b0636086c3903a1b0e48386c392121b0e0f986c387021b0e34186388cdb)))) (q (q (ReplayFast.packedGroup 6 0x176c033c03f00cf276c033c02500cf2734033c06702470194091c2990247048c0ebc1d70bb9019e2e880678bb6019e01f806780ce276a0aec38102bb191c0aec66b02bb25340aec68103f1019e51a806681f71ddc03340a585de02962d580a59b2600b62d0802d85da00b63638d5c804b0af4012ca35004b0b54012c801004b2734012c8ed004b239c012c8eb004b0294012c9d3004b0094016c2fb005b03ec016c5ff005b00b44e440fb9372180a016c08b005b049c0c84025946a009615e802591da00964758025814a00964e9802591ce00964748025939a00964dc80258646009651a802585aa0096400802589aa00962698025939200960018025939a00963018025824e00962f98025804a00b6032802d80c600b632e802d93ba00b6327802d870200b60ae802d86ba00b60f9802d920a18ea012c0fb004b00cc012c025005b091c01646038cf61722269c74b09a717fc269c8a90b910c8e26985dc814b2734052c057014b0bec26a4057939a015e04580a4807f276c01fc5db007f174401fc9cd007f0c8c01fc9dd007f00fc02bc75b00af239c02bc8eb00af0a2402bc34900af134c02bc0570321075e26983d680af176c02bc5d100af273402bc9b900af180c02bc66700af047c02bc60300af0a2402bc34700af0dfc02bc50d00af0c1c02bc34900af0c8402bc31d00af015c0ebc54d03af15940ebc78903af0e040ebc57303ad1e2608f87898c061e2645487898cf61e263c4878b87161e2e1b2878b93a21e2e20d844e823f046c08fc11f0f1717944e440a5814a27323c4c7350f1327243c4c6110bc91cd608d8735824e18f2052c177014b0374052c0fd014b0194052405783be015e02b873586fe0d1a2c4c2890691057640c826282b712b432e40ef82b6057201fc9db007f0a2401fc03f01df176c1a4403f864600fe4ee803e814b064c14c403f93ca00fe2e8803f939a00fe4dc803f8eb600fe475803f814a00fe2ae803f8e3600fe379803f894e00fe0c9803f807e03be1bf80ef895a0a6201fc5d1007f143401fc1db007f26e401fc9cd007f23ac01fc75b007f09e401fc15f007f03bc01f40a5939a02964f280a591d202960528589928a16264a3858993a616263af858984f216262c48735813e1cd627389c88b1323ac2c4c75b0b1309e42c4c1990b13027c2c4c9c90b13184414c40a5937202964e680a593ca029647580a591ce029647480a58eb602961bf80a592fa029625680a5903202960528589895e16260d7853e814b2734052c5bd014b0c7c052c0a50b1303e42c4c1970b1305e42c4c75f0b130f542c4c58913a50c8e4ed83238bb60c8e2e883238e6a273218fc323063d19e633c89d0863f0c7c3c4c5bd0d57000c0f2417f8c8e05fe394817e89b3274c26cc9470c71132e26589cc807f273401fc295007f0e8c01fc55d007f1bcc01fc4a7007f13644e940239392008e08d802380c6008e01f8023843a008e04f802289b301dc26cc4d90d571194355c0a303b501de03b86aa8e43270c390478793c61e1e16d844486eb27741bac73306e91d8e01481e48eaf0a243abc2d7068d06a64f181a985be06a2354c82712f917864f285e193561782342c6a90d0b26ac4f242578bee095e16280ca816f019405bc063016f0a6405bc60f139102c601e80ca80db1114036c06d089502be05880af816e02be05580af815e095e4ee82578d42095e12b868580c61a1622185f681b7036c342c0a301d9171e3ab89cc87cb209c4e643e38b8e0f8e6b283e38b460f8e6ca83e39ac20f8e2d083e39b260f8e1f183e59aba0f962ce83e59b220f9611883e587ce0c366f3830d86520ba2114c40704530b2c114c303043708a410d415d8d0a05760ae830c852f378c14bc3e51c3500564e48015852e005600a83ea85770aec3b14367807a0322115c22b06cd1e1660c87858ca2305a2d5cd950b570f8c2d5c5b10b551d463a88d2a8f0717d44e447818a3207ca3bac76f0eeb1c0c3bac3a50ee91dc61bb80c88ea31d44694476f85ee1dbe18e834a8e070794381c3a50e070c0c1a340a193ba0286050876e8d3f046c39c45278d3e0652116c9cd045b149c381421f845a087e10f89c88c3302340f245ab9bca16aa0aecc1902bb305c0aec65102bb05744e943df93ca0f7e0f683de8c2f1e543b8448389060fe2243c617090f1864243c48706c91dfe710877f879a08ea3bec97d0efb18cc3bec8f502551dee0b386348ef3078c10b477780ca0a623bac32106911dce1a984ac8ee30ecc4ee476f85ee0d2a3b6c0950edb145c0cb476b8dda1dae379876b93a21dae20d89e48ed313ac4e7476787ee1d9e1fa876787620f023b2c72d0ecb1abc10b46cd872e16e21f9c3f30d9b2734366c5270d9b1a24366c8210b69148e45f85238bc6092a267c2d7099f00ec06844478076111a1ffc94707110e7e21788e6853b384414ec6cd0a4508c6366839e809b133c026c04d046107ee26781fb809a0a72061c4cf018701340fd400d801a030a04dc04d01350b0e02683fe84b3013412c4249809a0922122c4cf048907fe0ff82c28b3701342cd45a98d9a16a21f1c6cd07c50f9e70883e684ab133c12a45ab9c2216aa1f2ce1107c916c636685b085d31b341744243809a090e26782428ec7133c5ef4761899e2f82008c01117f504ae357812b86ca04ae09589d082ff) (q (ReplayFast.packedGroup 6 0x1f164e987c5928e25f23e1c9e30f871eec3e1c16d04f11eae3de87ab93a21eae4f187ab8f761eae3d587c382da1f0e20887c391d6065a3d5c9d30f571f0c3d5c2110f571abc3d5c7ab0f8b1ef43e2c9d10f8b278c3e2c9e50f8b1eec3e2c86d0f8b21cc3e2c63b0f8b23f43e2c1730f8b25b43e2c9cf0f8b239c39247c393ca1f0e43987c390ea1f0e379872c8f5727943d5c7ab0f871bcc3e1c8730f8721d439647ab8f7a1eae4e887ab93c61eae45a87ab84221eae3dd87ab90da1eae43987ab8eee1eae4e787ab917e1eae4ed87ab85ae1eae3df87ab8f561f0e2ff87c383421f0e4e487c1807603523dfc603139d0ffe1ff89e48f7b278c3dec9e50f7b24043dec7bb0f7b21743dec8730f7b1c443dec9d307ff1c141ff471193ca1c463de87118f7e1c423dec9e50f7b24043dec1eb0f7b1ef41c447bf8d5e1ef637d82108f7721d43ddc8670f770b3c4e747b98ed21ee652d85c88ed319743b4c2990ed3069c1c04127824e273a218c9cd086316d4218c76908611ede361842a8f6b00f431a436380ca0d8e271836386c610e23d9c0970dd5168669885a18b421ece6a68d608dfb0e3c37ec9290889023e4e6808f811e10e2349c6fd13a9155e4e985579972155e3c2869283fb274c0fec38103fb07f4392443d850210f2171c1e305c707a4171c55713a107062b281c1807a0b8a0ddc9d1037707040ddca2d03751ec622880ec8f5f0b5c3044769905614b2387c76913b907f60c1866a83eb07f40fac1f50e1f2744387c70f13c902de03280b7816e1ebe1c0865c8f5b1eb43d7c35305311eb61a187ad88aa1eb623d84108e4f0e3c393c35d0e4f1c9c1fe47ab824e1eae2fe819a8abb08242aec55d05291ea64df87a9904625f20ebc1d713b51e9e36f865c8f4b273c3d2c5ff0bc91e8e27585b48a67174439644978782125e076849780ea125a0afc15f0a651e7e3b3879f87821e7e51f83fa8a7701d429d479d894e06723c9c9bf05e51e461a98791861e16d23c7cd430f1f1c1c6a0478d902a1e364a2897c8f1327343c4c0910f130b4c32d44d193a613460c584d1929a1c92080c9cd02031344080c6a102030c5c080c08b02011d5638d87558d5e08422a1c69d0a871d6c2a1c8eb0a87278c2a1c0890f0d141e4e98507929e150a044c38f01130e34044c38b011318d4044c9db01130b6c345405d811201763aa805d8f12017602e80c881bf278c06fc2bf0a0d02c6365863480f7196c03dc0df00f71b944e94017807a005e058801780f6005e00b80c88c33029c30c478b939e1e2e3b9829880f700f403dc0b100f7032403dc07b0aa11e263aa87608bef0f442fbc2c70891147e3c489d081971e2c065c09d0197021c065c5f701970e94065445388a6147e22e851e8f1703243c5c0d30f1702ac1d247898a8e144a0dcc1b9071109c605982708e3f138c38f477782ce1892339c673139d1d8e1c0865c8ec3034c3b0c0710ec51ace01d86b38d661d5223bc47705891d5601c872b807a18d2394c9cd0e5320cc3ac403f807e274a370c6c50dc100460088c108e43004460741ff83fe1d82308c8390c2320f44f441278c22049e09389c88e3f1c7c4e647098fea1caa2e4c5c9139d148e1c78522884b10944ea468d8e4227520b9c75b02e505a63aa89cc808b05a4022468b89921a32167c0910d150a9e16782a68d9712ec365460b8c16273a1cac39513c517962f289ce8db31b644e640cd819a07da372c94707a90c966a383259a920c961928d428d03125c340ca2d0939048e69a81239a62048e6a581239a8e048e6b3812289b7087c26dc4db13b9189e4e686278ba616d22eec2db0bbb278c47644d3840e134e28684d39316134a28dc9d50a37176c17944d393ca134e0fa82f4894b2754252c6fb0cd10efe4ee83bf904618321dcc2d513b50e1e0b382f2856b319c15ac17918d1040637289cc80e30324038c07101a5009601281018bb604062e88101856a0402191c9d3064718ec191c9090647241c191c8e90647239c191c381064707e4191c32303e502f605e8387870e1d9a0d6c3b903590dfe08e837f822a0dfe1e0837f867e06b61d583be82031244080c9cd020304040d6c9dd035b0c2c0d64101939a040608f810187ae040604f8100864b3504192c7070801048e6b1812385de048e01681228647253439442b58ba20ad64e682b589021d6a123c32513cd075e31381d794ea18820d6c1930a3504064e48101897a04020c9c065053105fe0e3831082b70d9431b41238efe048e38481239b2616aa082c9cd020b0c2c2654101813e04064e4810189ce129207dc3ab056903de080810480cf06c4310403f835e00fe1c4803f870200fe47f817e804b176c012c5d1004b276c012c03f004b2004012c2d5004b28d4012c2bd004b0b24012c02500cf2794033c0f700cf019c07d40f7939a03de4e980f788ca03de47680f791d203de47580f780ae03de17d80f783ca03de07b8123800a048e03281238ebe048e0c9829881f7273407dc9b901f7251c07dc8e701f70dfc07dc12301f7277407dc4cb01f7272407dc5ff01f5048e1c0815a80cf2794033c9b900cf23f4033c63b00cf06b4219402593b600962ed8025807e009615e80258ba200964e68025804a019e03381238616048e17d812393ba048e476812391d6048e0458123823e0642033c5d100cf) (ReplayFast.packedGroup 6 0xa162868285850a0b461ec82d1917e0b4631d82d1840e0b464c6849c850b25f4142c399050b278c142c8bf050b18ec142c4d30e5907f63dd81fd88c607f60d381fd804607f61a281fd85ae07f64ed81fd8f4207f60fe828587f20a161fa828593c60a161ee8285817e0a1613c828580960f020fec02303fb0b5c0fec9db03fb273c0fec16703fb069c0fec9e303fb22fc0fec7bb03fb118c0fec34503fb06ac0fec5dd03fb1e540fec34103fb0b340fec33b03fb21b40fec87303fb097c0fec63b03fb12a40fec49103fb18d40fec27903fb0f5c0fec20703fb27240fec03d03fb012c0fec12503fb09dc0fec73b03fb0f040fec0b303fb127c0fec209021106ae3d081ab8f2a06ae4ee81ab93c606ae43681ab90e606ae30b81ab882206ae27e81ab88aa06ae4e981ab835607f60b381fd939e07f612f81fd91ce180a0d5c483042d008e4e7802390ea008e4398023850a008e0d5802393a6008e01181fd8d5e0bda011c8730047069c011c9e300470a14011c86d00470c74011c1ab0047274c011c1790047008c0fec1fd05a322a4168c8b505a31344168c3350f7d07f64e981fd93c607f631d81fd8e2e07f647381fd91d207f648481fd83fa0b4626882d187020b460f982d186460b461b282d1866a0b4633582d1821a17c2011c7bb0047118c011c1a70047008c168c28d05a30b441b4c9e307ad06ae14281ab834e06ae23181ab8f7606ae43681ab90e606ae43a81ab83d206ae21281ab842e06ae39681ab82ce06ae0d583518c760d461ee83518d620d46093863c8357118c0d5c873035721d40d5c42503571cb40d5c31d035705e40d5c86703571eec0d5c1a703570a140d5c1ab06a3278c1a8c8b506a322fc1a8c9db06a31d6c1a8c91706a3097c1a8c66706a30d441b4c97d06d3077c1b4c35d06d30d941b4c39d06d318b41b4c0c906d314f406a43518a420d463c587bc863b069c18ec9e3063b1eec13c42d182ce0b4608d82d186fe0b4608e82d1822a0b464e482d187820b461df82d186d20fda0d5c1ab05a3278c13c41ab939e06ae0f681ab82f206ae0b681ab83560b4616880d485ef084417bc6ed0e590b464e982d185ee0b46168831d82ce085a17bc9d305ef061c17bc4d105ef1bb410842d1807a0b464f182d185a20bde31b82f791ce0d92168c8b505a322a430242858f760a16231828593a20a160f68285834e0a16436828590e60a1610b828582ce0a164e7828593c60a161ee828591ce0a1613c8285824e0a160b682858c06274a011c1a70047278c011c867004721d4011c873004721b4011c7bb0047118c011c7a100471e64011c9dd0047008c142c8bb050b0a14168c71705a30b4417bc42505ef274c17bc8e705ef0f5c17bc1270b910b4643982d193c60b4645d82d190da0b4631d82d190ea0b4639682d18d620b4631e82d1824e0f72142c463050b2744142c1ed050b069c142c9e3050b219c142c875050b21cc142c86d050b1eec142c7a1050b0a14168c79905a32774168c8bb05a30bdc168c9db05a318ec168c20705a31d6c168c31d05a31cb4168c2d106a30d44339c4d30ce70c244be42d193a20b4619b82d186420b4616886a2863b118c18ec1ed0421008e4e7802393b6008e4f1802391d6008e3ad80238ce6008e011831d86ae0c76143831c8ce71d6c339c9db0ce713dc339c6870ce71ecc4e44605866a172218ec9cf063b273418ec30b063b0d8c18ec25f05310bde17b831d863a0d42274c63509d3049c274c60509d306443ad41a7939e069e43981a790ea069e0d384e9842e13a631284e98d5e1cb20d3c2db034f118c0d3c7bb034f21cc0d3c867034f059c0d3c1a709d31abc274c20909d307b4274c75b09d31b0c274c6c109d319cc274c9cd09d310e4274c30f09d31bf4274c4e90e231df408446738a7219ce4e4867385b619ce36186738f6e19ce4ee86738bea19ce38586738d1618d20d3c75b034f21d40d3c873034f08440d3c6c3034f1c440d3c9d1034f1cfc0d3c9d3034f118c0d3c2db034f02240d3c44f034f10640d3c787034f219c0d3c667034f1b040d3c673034f27740d3c101034f14e40d3c7ad034f27240d3c97d034f17d40d3c1df034d19ce14c867389d619ce339879d91d61e764e6879d80ae0bea388c2db0e23118c388c41b0e23022422741a782ce069e3ad81a78dfa069e34581a78c6a069e0d3871186ca18da231c85d08c71e74231c87308c7118c388c3890e231eac274446393ca118e4a384628a2f145c0c8446393a6118e23187118e221f0e3d587c388061f0e3dd87c38f861f1e27e89dc8f8b04640fb47c388061f0e3c587c384be273a388c9d30e231f0c388c8730e232174388c7ab0e231e74388c7bb0e2321d4388c8670e230b6c388c75b0e231bf4388c4e90e231cb4388c2110e231a4c388c1090e231d6c388c69d0e232744388c7110f8b1df43e2c15508891a76093869d8d3a06423bec6350efb18f43bec5590efb1df43e2c5130f8b05e40cb47c390e61f0e3ce87c38c4a1f0e43a872c8f7b13f44ee479d8eb61e764f2879d8d5e1e763dd879d8f3a1ef63de87c38f561f0e09387c385b61f0e13c87c3811211123dec4a704211e763dd879d93ca1e76357879d8eb61e763ce82108d73274c35cc1af0d731a9435c47ab8f561ef63de87c393a21f0e4f287c390e61f0e43387c38f86))) (q (ReplayFast.packedGroup 6 0x77c1b241b993ca06e648081b983721d3228bc2ff13b90d7e4f2835f8a620d7e266835f826a0d7a24ec179093b069411f42978b460cea11cc2390a2d02966a380a484b3176c12c4177804a0962016c02d02ef05dc14b42c3851a092a082c10513b9099e3ad8267893a099e2e482679392099e093873882fb25140bec97d02fb05f40f5421593a208564748215899a085647582158eb6085613c82158ebe085212cc6fb0e59095e2ed8210849f193415c401b8586006e00d825883bb17240eec9d303bb078c0eec16d0337273c0cdc667033717240ee4083849e145a028c05101070124041c6730107020c12b4093822a024e0ba819a80df1694037c26700df1b1c6b2405180a201be029806f812601ba2a3c1df03f105860b0854783e6151e59e85478a8e2cfa0eec57303b91966610829e852f118414bc5ab052d181609385b18e3e0a62022c0610089136e36589c88927273c249c65d0927296c33342c585aa1822068c09101a3273c068c4bf01a317fc068c7a501a3276c068c66701a30a64068c9dd01a316cc068c36301a325f4068c2ff01a31b4c068c1df01a3274c068c54d01a3015c068c1db01a3127c068c03d01a30b14068c9d101a30344249c38f0d59038e4e780e38192038e36180e3858a038e14c80e381c6124e03280fc881b273c206c8a1081b22b4206c4db0b91080610089da87a30b741e8c7f10dd10bd62ed82f5894e1cb210ac21505eb065c17ac6af04ab05e433c424f85ca08e20f7c94312f9013e02781ee846b10340c840f9846603e611a80f984aa03e62d880f9857203e669b860481a3093c06840ad8c7a02b634a80ad8c6e02b609380ad939202b601e80ad80c61cda040c0ad01030bd4040c0bb0103020407c40ad80fa02b605680f88577219432b41bd837a27420f7c2c703dd058e13a81638812058e2d9816382c60642159c2b305750cbe4f1832f914e1c52100c7a10403181c100c1b104030804197ca570c41058e0938298827b279409ec127027b273c09ec299027b064c09ec49f027b011409ec071027b0f4409ec13d02c7051c0b1c03502c7124c0b1c163065f0cbc4f346058cb2181235dc9d30d77251c35dc8e70e49093e03c824e8b83170412a46598cb20aba131c81504c51a8e36286a3832610e2257c9e5095f04d425746738d3219ce055806e895f2794257c4af0ce71914339c9450ce724440f9466b887219ae32d866b816e274a014c699005300a40374465858e11961698464889b02b422641bb82e206ea32cc29b0549185630a89ce8c9b08cc12a462993c618a61c687868c3b176c312450b8a162752308c5db0c2110a621489d48c2f1d044ee44298bb610a2193c32713a918561c086668c2326cc3a2460f846a183e2d8860f9a6e181615b86059a9a181610f80a59ace029613380a4864b0c944e845fb8716278a2cec59d0b550f0e1e185048a7b0b8411bc2370a7917c660c85f18cb2305a193c5db0f25091e19382468bbb27542eec9b90bbb0094179429f853e177214ec2e1053b165c14ec237053b08d414ec53d0539170604d823281df3064077c0ef182d155e11a85b087c704943e2429d8b620a72072c0e516e10c960f98325899a0c964888512856b0ad42ab421f843e0c9215dcbb5057507f60fe83e2809b0ad4026cbb5009b087c02641fb856a07ee5da81fa81872ed40614233976a08ca200c21f080116a60fe85a8856f087c15b4243856a090e5da82428017087c005429b856a0a6a006c00d0b830ad42e0440b856a102e006840a8bbb0ad463845b1843e34822d5c1fd1b2100460088c2883ff07fc5fb45a1802230aa2c5c2b518e5154615a8c748a7b087c6914517843e3492230c1fd1b250cee0fe8d9481cb2dcc072c0e5067500ce4e4803380661182285c0250d19011e023850b8096077226ec0870aa1136e30784db8bf607e214ec1fd053b34ec14ecd37053b354414ecd65053b168c14ec267053b16ac14ec29d09b7364c26dc78f0b4106b614181ac82bf057c0cb41db82da09aa052c1fd014905de281861c814b358c05240dd93a603760bb80dd93a6037606e81da89af273426bc4eb0b6d134619084d185f61352190c32109ad127e032849f89ce127e08089dc893b1ee44e7446393761aa211fc23f13a1093e12789da82630e04098c74f0c990036008800d98620032008c1ff00230044098cbf50263118c098c9d102631c84098c13117fd118e0ff84638022118e1c98bf4843f136c10fc9db043f087c231c46313b9120e4f188e683ff2ed40ff446389ba118e3a189c887eb088429643d98c2218a21e1c77f0b590ebe41783af8d761bba1d4c9d307531c143724369929a25f20e1c1cd0387070c2724341851a0d06141834193ba0d0627584b286470c8c30a433b8b16274a174cd3b05d3353c174cd5105d33504174c7071a690a5e2d8829785d20a5e6f282968647142c729431d929e0c764a283c285ef025428b42d187520b461d781f6850b2734142c82f0f45044e14c8113822619720fecd8f03fb0a346c6402f805e0dca0d5c6af035717bc1c441a78c4a069e10b81a78d5e1cb2047c065011f13ac047c4e7011f0d4c047c08f1391008e436802390e6008e43a802390ce008e3dd802388c6008e0d3802393c6008e01181ab868a06ae19d81ab85ae06ae4ed81ab835607f60fe828592fa) (q (ReplayFast.packedGroup 6 0x11e02380c1821202b64f280ad93a202b648080ad91d202b613c80ad86be0952023c2db008f0004023c9cf008f0424023c0ad0eb5000604880018002011e4f18047808e0b6a05ac9cf016b175405ac465016b03f405ac065016b0a6405ac75b04bd011e4e78047808e02d63ad80ad93c602b622280ad84be0d52023c537008f00f4023c6e30eb50006023800080f31fc403cc9db00f31fdc03cc7f500f3182403cc1c100f3272403cc5ff0a91011e4e780478fea011e04880478fe2011e4ed80478fee011e06480478c12011e01e80479392011e2ff85488003000402340578eb6015e47380579252015e12f80578c7a015e1b280578cce015e351805783be25f2023c9cf008f01ec023c091008f1d6c023c8e7008f24a4023c25f008f18f4023c365008f0a64023c667008f077c023c5b312f9000603d800186ce00064e780018002011e48080478526011e0bb80478df6011e45f804791d2011e4ed80478122011e34c80478f1a011e13c80478266011e0bc80478a3e07ca000c9cf00030d9c000c07b0003274c000c9e500031d6c000c8e70003015c000c2f300030244000c04700031cb4000c1e900030594000c16b00031bdc000c6f9000309e4000c25f00030d44000c179000319ec000c66700031a8c000c299000325f4000c917000303c4000c1df00031534000c573000303d4000c50d00030d94000c1d9000318b4000c0e100030364000c0eb000327a4000c00100f3279c03cc03d00f3156403cc0b501a5015e4e780578122015e02b80798d4601e6056872280af274c02bc0c100af176c02bc09100af175402bc8e700af1d6c02bc9cf00af0d9c02bc0e300af245c02bc97d00af015c03cc71b00f309e403cc25f00f305e403cc66700f3077c11f4057939e015e14a8057871e015e4ed80578122015e47380578eb6015e4e9805780ae01e60688079939201e601d8079851201e616b80798a4601e62678079849a01e6111807881c70304071c9db01c7176c071c09101c71754071c75b01c7273c071c05701c7097c071c7b501c5030604880c18eb603064f280c1939e030603d80c1917e030625480c1865e030631d80c19392030610380c181e6030605680c1818204160f4810592fa04161ee81058a1a041609280ec8183273c060c8bf018312a4060c9c901830a54060c0ad01831754060c97d0183030408240d783d2085a060c9cf018301ec060c6b10183134c060c6e701830cd4060c337018312c4060c4ad0cb902b636280ad904602b619889dc808f278c023c07b008f1cb4023c091008f011c056c9db015b22fc1a8404780f6011e04880478e5a011e4e9804793ca011e4f18047808e02b641180ad93ba02b614080ad815a030631d80c1871e03063b380c182ea09e2056c917015b1ac4056404785e6011e39680478d5e011e048804793c6011e1448047877a011e31d80478cfe011e1dd804781ae011e4be80478a1a011e1eb8047808e0306060828e877b02441dec72d077b278c1dec91706a10bee1b481f88047008c43c407980f20bea1ddc38f077722fc1ddc3f707770a244ed428f87820a3e14781f686cf0eec1b3c09106cd0eee4e983bb82da0eee4f183bb812209e2153c3bb054f279c153c3c507790a3e1be83f680f701ec04840b188ce113a040c063010302dc040c9c9010322a4040c5ff016101ee2d0807b93a201ee2a8807b939e01ee03d808182c602064f28081873602060f680818eb602060cb80818322020612f80818cce020637080818c9e02064be80818a1a0206389808187be02060038081824a020626d854c80f7154403dc9d100f7168403dc60300f70a3c03dc75b00f705cc03dc19700f70d8403dc08100f7080c03dc56d00f7068403dc65700f70b4c03dc0d300f7175403dc1e500f700f403dc51d00f7251c03dc07b054f1ea428b408193a202060c88081832e02063018081851e02064e7808181020a9e4ee82a78f520a9e3d282a78a1a0a9e4a382a793920a9e092871281030a54040c9d101030d84040c6a101031dac040c6f301030bcc040c5d501030cc4040c081054f2724153c2a7097f16a425fc4bf13b502064e8808193ca020620d8081837a020604081e48c07273c301c5db0c071cb4301c75b0c07097c301c6670c071b842d5c6d312f916a616985a9880e11222d0c9d10b43274c2d0c16d0b43065c3ad45518aa20d9e4f1836791ce0d9e3ad836783220d9e09383678b420d9e13383678cce0d9e301836783160d9e2a683678fee0d9a2d0c9e30b431fd4301458b8dc2162e26587228aa3278c2a8c9d10aa3274c2a8c16d04f114763ad851d83221476093851d93ca147620d851d8c6a11863ad8461871e1186494844a87cf16a41f342eb85d616aa151c5a105450046008851c8677168428e41ff83fe3032122c1ff181508ce119824485df0bbc19d42ed85da1182151c2a30aa1147628e855085430a842c5403f807e2792301c603139d1a8e41386a28dcb1cb410842fb85f6273212cc9c704b11b1e3b489ce892f125c4f246ad858e1e2232cc65913a90f463fa83d0893f138c24f41ab83da06aa019c77713a9006600c80328d031a044f246738eb61bf232dc77713a91966376829485f70bec32d45bf990216fe60386588b4b04342df43bd877a07da174cd4f05d30ba46a145a3871e168e1c686348a63) (ReplayFast.packedGroup 6 0x694030c0610127112c049c20701271274049c513012723cc266406191ce01861b2835880af273c02bc4bb00af1d2c02bc63f00af0d940cf4035833e1512007c42f001f250c27240018002003e4e8800f93a6003e0ed875a8003274c000c00f00030184000c1090003000401ac03500af015c049c9e301271a34049c72d012707d4049c167042d015e01a805793c6015e4e98057801e015e03080578122015e08480578126015e02b80b58baa02d619580b5852602d631d80b587ba02d64f280b584f202d610380b5824e02d608e80b5939e02d602280b58d4602d64ee80b5878202d64be80b58db202d6286817e806b274c01ac00f006b018401ac109006b00d405ac2f3016b1cb405ac1f5016b059c10b4035939e00d6007803580c200d604880358d9200d64ed803593a600d608480358baa00d601a80b5812602d605a80d9852a03660fa80d98df603663ad80d98d3e03661ab80d9832e03664e480d9824e03661df80d98326036636c80d981e6040205ac9d3016b003c05ac061016b024405ac109016b1b2405ac9db016b1c6c05ac167016b126c05ac75b016b1a7c05ac357016b272405ac127016b1a8c082406180c202d64e980b5801e02d600080b584b202d621480b593ca02d60b380d680c31894030c00f00c3059c4ea40578002015e45d805793c6015e45e805793b6015e16f8672801f003c02bc9e300af015c030c9d300c32744030c16d00c3024413c4057801e015e000805793c6015e0488056801f0184007c0d9001f00f4007c9d3001f0244007c109001f003c05ac0e1016b085c05a40f1871e03c645d8444816b032405ac0b505e5038601e80e193a6038604880e18212038610180e18192038614a80e1816a069a06cc09101b3000406cc75b01b3064406cc12701b318d406cc5a301b3156c06cc8bd0d9d0186193806180c20366007821680c3018406cc00f01b3187406cc2030e590186312800f8122003e4e9800f801e01864e8806182da01860cb875a801f0244007c001001f003c030c9e300af22ec02bc9cf00af1d6c02bc8e700af03c402bc97d00af1a7402bc63d00af14c4333400f8002003e1f8800f8eb6003e4e7800f80ae003e16d844480030244000c9d300030004007c9d1001f131c3ad4001801e0006000806193c601861eb8061824e1a8a000c9cf0003003c000c9e300030004030c06101b304741eb406193a60186007806180c2036606c80e181c203d64f280f593a603d600080f5812603d61e080f5801e03d64f180f580c203d607a813386da04ce0a883dc81eb01144ee40e18746278a06cc9e301b30364070c10901c3085c070c97d01c3035c070c20301c32794070c27901c3239c12040d9864e03664f180d9842e03663bc80ac80c30004030c00f00c3278c030c16700c3273c030c51b00c30ed4030c04500c32774030c06101b304741ee406193c601860b3806193aa01864e980618db2018606c806181c201860498061874601864f280618aba01861e080618eb6018613c806187ae0186375806183a201860e98061827a2722022c11f07ad003e000800f93a6003e07a800e806b047401ac40506ad003e4e7800f8d92003e4ed800f801e00d6030803593aa00d60498035871a00d601a80458baa01163ad80458dd601161ab80459392011608e8045877e01163cf804593ca011637d8668806b1b2401ac9db006b003c01ac061006b024c01ac38d006b1d6c01ac6eb006b0d5c01ac9c9006b047401ac3bf006b0db401ac045006b1b6401ac0e1006b036401ac465006b0a9c01ac035019103ce0e9849680c32754030c9cf00c31b24030c9db00c30e1c030c5d500c31024030c6eb00c30d5c030c9c900c3051c030c3bf00c30324030c4650db1003e364800f93b6003e079800f82ce003e10b800f83ce003e049800f871a003e362800f904e003e411800f801e018621c80618d5a01862e3806193ba018603081338a6e04ce0e3813386da04ce01a8133832e04ce20282a681e7059c079c0d701e7085c079c62501e703cc099c9c902670414099c9cf02671894099c0f302672724099c2030267024c099c38d02671834099c75b02670db4099c19702670d5c099c69d0267071c099c11d02671b64099c26f0267138c099c13302a712bc0a9c50f02a71694237413391d218a2082c5d5020b1d6c082c197020b273c082c1c7020b1b6430640f581ea0416384875a81eb000407ac0f5020b2754082c5db020b0e1c082c9d3020b0414099c09302670e34099c75b02671bac099c19102670474099c79f02670f04099c9dd02670fdc099c34502670a24099c9c9026719cc30f410593aa04162ed8105894a279207ac00101eb059c07ac61d034d03ce3ad86ea8003024400040f1904603c64ee80f1904e03c636280f1899603c639186a2808f0d9435e400193a600060008047808e03c608480f181e203ce0b680f393c603ce4ea80f3852202b60f480ad83ea02b2078c9e304f103ae4f180eb91521c5a071c59d01c713bc17540d193c6239a060c75b0183065c060c16d018305e4060c9d50183174c060c5d90183172c060c25701831d54060c4250183071c060c51301831284060c0fd01831b64060c35f01830194060c9dd0183054c060c8f30183121c31540478002011e4ea804793a6011e148804783c6011e0f4804783ea))))) (q (q (q (ReplayFast.packedGroup 6 0x120403dc09100f7015c03dc61100f7084403dc30f00f500a601480818122020602b80818eb602064ea80818ca602062538196805300fc014c5db00530004014c02901031a4c040c9d10103015c040c97701032404040c081015f2774057c7a5015f2724057c09f018102060008081807e02064e780818ba6020618d8081899602064e48081812202062ff85b080530204014c001005300fc014c5d3005300a4057c9cf015f1d2c057c9c9015f027c057c169015f2774057c75b015f02bc05bc4ad016f120414c40af861e000202bc9e500af1d6c02bc00100af015c057c455015f0c3c23d405780ae02064e980819152020645a826680af00a402bc03f00af273c02bc75b00af000402bc48100af18d402bc29900af0c3c02b40798dfe275202bc4ad00c100fe3ad803f807e015e45f805793b6015e04880578002015e4e78057861e015e240805780a2015e36080578532015e4e480578872015e25680578686185a01fc057007f00a401fc001007f00fc03cc29100f3273c03cc09100f3104403cc07901031204040c07b01030ecc040c9dd01030f4c1d6407b832e01ee0bc807b8d5e01ee23d807b865a01ee0e4807b87aa01ee36086dc807f00fc03dc9d100f7024403dc02900f7000403dc41100f715bc03dc12700f701e403dc9cf00f701ec040c3b301032774040c3d3075901ee000807b88f601ee290807b853201ee396807b80ca01ee2ea843880f3024403cc30100f30c6403c403f80f600fe02b803f812200fe014803f800200fe208803f8ade00fe135803f824e00fe31a803f807a00fe29b803f81a600fe0d0803f842e00fe4e7803f82d600fe0b2803f853200fe01f80818d82020625680819392020621c8081868602061a280ae80f7024403dc02900f7000403dc30100f70c6403c40578002015e4e7805780ae01ee4ee807b80f602061e9808188220206240829880f70c3c0004079882201e62b78079832e01e639d8079824e1caa02bc00100af01e402bc9d100af1d6c02bc9d500af015c03dc521052901e64e78079812201e6014807980f201ee16e807b87a201ee064807b939201ee01e874680f3000403cc31b00f3024403cc02900f3104403cc48100f3076c03cc3b500f3274c03cc43900f302dc03cc0810cf5015e18d8057876611ea028c6050321011614389ce807f273c01fc71f053100d606889ce80530244014c0010053273c014c029006b049c01ac11b006b272401ac71f053100a604883d680031d6c000c03500031a7c000c9c900030004014c05700530244014c3570053049c014c029007f176c01fc493007f0a6401fc72d007f16cc2d54029806a00a63ad8029807e00a61ab8029823a00a608a8029824e00a6048802980f200a61958029939e00a634f8029939200a60008029808a00a61438029853200a64ee802982ce00a61b180298b6600a636c8029862e00a617f802984ea00a63b08029805201464f28051829a014603d879e807f146c01fc001007f00fc028c65913a100fe3ad803f83b600fe000803f806a00fe4e7803f80ae00fe03c803f81d600fe08f803f93ba00fe048803f81b200fe01f805180a203ce08e80f3829603ce0a8879e807f23a401f40eb8eb60d5a028c75b00a3273c028c00100a301e4028c8e900a3015c028c65900a32744028c1db00a3014401fc9e5007f1bcc01fc947007f09d401fc657007f239c01f4051806a01463ad805181220146000805180ae014603c8051939e014632c805193a2014606c8051865601460758051824e014608d8051823a014614380518cce014614c805184ca01464e480518c9e01460328051881a014603d805180a203ce15480f3855a03ce07980f591ca03d61e080f58d0203d637980f5857609d2079c3cf01e70e7c340407b80f603ce47385c881d71d6c1ab40ab93a202ae05581ba81c30adc10f40d9822a1c6201fc855007d034614c80d18cba03460d18380812704c4049c749070101ee4ed807b9146080203cc9cf00f300d403cc9e300f31d6c03cc69f00f3272403cc09100f30e5403cc35700f3276c03cc3bf00f30e3403cc12700f3065c03cc06d00f3064c03cc2870db5015e01a805793aa015e0b38624806b015c01ac07b006b015c01ac9cf006b024401ac03500f3278c03cc00100f31cfc03cc079012703ac049c0d104cd015e02b8093904e024e411809393ba024e049809080af036402bc05713a1036601a80d993c6036600080d993aa036647380d98122036614880d984f2036613380d98d5e03660bc80d9834a036630d86b4816b0f0c4f2405793aa015e4be80578bde0a4201ac03500af01ec02b40618976018626480619392018630b89da80af00d402bc9d100af000402bc70100af279402bc163012100d6000803580ae00d637680358e5a00d62ed8035812200d62ea8035939e00d60308035853200d613280358cce00d603280358c9e00d607e8035887200d601a80b5939202d616280b580ba02d62fc89da80c312043ad40358d9600d601a84e880af018402bc10900af000402bc9cf00af1d6c02bc73900af120402bc9c900af199c02bc64f00ad024e36280938b16273a030c10900c3049c030c00100c3273c030c26300c3199c030c64f00c3015c030c9c900c3027c030c35500c31d6c030c9d500c3065c030c17900c30a44030c6af00c3) (q (ReplayFast.packedGroup 6 0x2d603280b593ba02d607f80b58bd202d616680b5807a02d605d8760813f009404fc46b01170094045c30f01171d6c045c47b0117273c045c4810101018618780618c6a01863c5806081030ecc040c78b13b9014604580518102014608d8051939201464e78051804a0146028809081170094045c9cf01170204045c1890117046c045c9c901171c7c045c127053102063ad835680b706b402dc05b01032744040c0ab0103032c040c1290103050405e407b816a0bc2031c50505e101762d782f080a705744e94019800200664ee80198616006633580198a7200664e4801980c6006607f80198032014e2618053824e014e2e489d280970004025c30700970b241a3403793ba00de4178374804b0004012c75b004b0174012c9cf004b012c012c481004b1244012c9db004b0a24012c025006f268c01bc9e5006f134401bc321006f016c01bc08b006f00dc0af402580020096012805380ba014e02580538eb6014e4e780538902014e248805393b6014e144805393aa014e14880538d5e014e029807b811601ee04f807b89a201ee4e4807b8e9601ee25d807b915201ee45a807b8c7e01ee2e4807b93a601ee349807b93a201ee1b2807b8c6601ee0dc807b89ea01ee27c807b838a01ee24f866480a70094029c05d00a7012c029c75b00a7273c029c48100a71244029c9db00a70a24029c9d500a70a44029c6af00a7065c029c03700a72794029c6e100a725f4029c8e7048100de000803789a200de19080378d8200de0298037806e01ee36a807b862603fa025c07b004b0244012c75b004b0174012c9cf004b0094025c0810097049c025c9b900970004025c1970097012c05fc491017f177405fc9db017f069c05fc72d017f0a2405fc209017f199c05fc4a7017f1b8405fc9e5017f25f405fc4d1017f143405fc6d301b9012e3ad804b80ba012e4e7804b804a012e040804b832e012e02580bf824e02fe4dc80bf8d3e02fe08e80bf870e02fe05f80d181a2036606c80eb93b603ae1c880eb87ee03ae1e080eb93ca03ae25380eb834e19a206cc75b01b3020406cc12701b31a7c06cc9c901b30364075c5e513b9036602e80d98ff603664e780d99372036601280d9870e036606880d98eb6036604080d9824e036634f80d9817e03660cb80d982f203661bf80d993ca036625380d98cd2036637280d981b203ae35d80eb82da03ae0be821481b308bc06cc5cd01b303ec2b840d1804a03464dc80d18eca142a05fc9c9017f0a3405fc289017f0a0c05fc9db017f277405fc7fb017f12f405fc733017f139c05fc677017f144405fc65f017f12ac05fc8a7017f22cc05fc1e1026d02060c8809080db2514036c94700d901764e7805d8eb60176048805d83220176093805d832e0176040805d93b6017605f805d93ba017645f805d8bca017614c805d885601764e4805d80ca0176256805d80ba03f205fc75b017f024405fc191017f049c05fc197017f064c05f40c1859a0c7a05fc001017f024405fc30b017f0a0c05fc333017f0d1c05fc06b017f03fc05fc2cd089902de3fd89da815f081c057c98b01d902b6089854681030004040c09101031a64040c28901031d5c040c2d7010300c4040c30706e501ee4ea807b82ce11ca036c75f13a5015e61282a2802f2fc40ff40018002005e4df801788e6005e0008017936e005e3ad8017802e015e1f48786807f274401fc18b0d6d005e02b80178eb6005e0008017936e005e4f18017802e00fe1c5803f93b600fe1c6803f871e00fe4e7803f890200fe01f806d899218d201fc9e3007f273c01fc481007f0fbc01fc38b007f276c01fc38d007f0e3c01fc091007f064401fc197007f00fc036c04b00db1b04036c66300db18d4036c03d00db159c036c0d300db0b4c036c03100db1b5412e40578002015e4df8624802f000400bc9b7002f26fc00bc9a7002f279400bc9bb002f1d6c00bc44b002f015c00bc001002f269c00bc9e5002f26fc00bc01700db10944e940178002005e4df8017936e005e4f18017934e005e4f280178eb6005e2258017888a005e0368017802e01ee16a89da802f275400bc9cf002f120400bc667002f193c00bc651002f059c00bc41b002f274400bc417002f00a400bc01700f700f403dc4c100f7024403dc29100f70b4c03dc9c900f7064403dc19700f7122403dc47f00f7049403dc11900f71cec03dc6d500f707dc03dc3a713b9015e109805789120fea014c4c90053005c014c601005317cc014c365005317e431b40178c6a005e13285f880030244000c9cf0003005c000c001005300a402bc9e300af100c02bc07b00af12041aa40178052005e4f1801785b6005e03d80178002005e014801793c6005e20180178322005e05f80178a6a005e0408017939e005e1c7801780ae005e2248017818a005e0fb801785a2005e20180178902005e23d801788b2005e00b863481030c3c000407b800201ee014807b93c601ee201878680af024402bc00100af00a402bc9e300af100c02bc9cf00af1a7c02bc051139100fe2fb89e28053273c014c75b00531204014c001005300a401fc3b3007f277401fc9cf007f1dcc14c4029805200fe01f80578122015e02b807b8eb601ee0cb807b80f602064e9808182da020617a8081815a084203dc03f00f71d6c03dc00100f7273c03dc02900f7) (ReplayFast.packedGroup 6 0x66c021c1dd00871534021c1f9008701b4021c9d10087010c066c20f019b03b4066c047019b033412840a3814603c603089cc8147028c078c19d01e3176c078c75b01e3059c078c19f01e30474078c12d01e30184078c9bf01e314cc078c42b01e31a1c078c9dd01e31b04078c9c901e313f4078c47101e3057c078c9db01e31324078c49101e318d4078c9e301e303c4230419d814606763ad819d82ce06760cf819d837206764f1819d834a0676030819d939a067608e819d8baa0676096819d859e06760ce81bb85ba06ee1a281bb8cf606ee14c81bb80ca06ee27181bb89d606ee4e481bb93ba06ee22f81bb8d6606ee47381bb84f206ee2e481bb8e7606ee4e981bb88ba04ca0dcc0a303731d6c0dcc19f037302240dcc2db037304b40dcc78703730674048c0910371028e3ad80a382ce028e0cf80a38102028e0dd80a3814607164f181c181121e1a051c29901471dcc051c3530147023c051c9dd014723ac051c47b01470d8c051c2cd01470a0c051c9c90147028c0e0c09703831acc0e0c0a1037f1cec24a41bb837606fe4f181bf892206fe4ed81bf853206fe03281bf86a606fe294857483770b6c0ddc08f053106e622b82ce834b26e44f1419d81920676359819c83471acc0d1c5ed0531023e2f5808f811e2772078c52101e32744078c41f01e31084078c76b01e3274c078c45501e32794078c45b01e3114c078c61901e30f8c07840198ab600664f180198eb600620bbc76f02ed068603081a1939a068641781a18dde068614189dc833f273c0cfc5ff033f27240cfc75b033f097c04b419d9392067638f8298832706140c9c18b086d062669b813c805300a44e741818b52278a072c13b01c905fe4a3817f876625f2082c8bb0e4d015616d8104807f061401f404f80aa013a072c14301c903ae13f80eb85ae1bba03fc27300ff00ac03fc07f0a5d003e00780eb8d2a03ae31e80eb8c6203ae4e480eb824e03ae0bc80ea801f184c007c00f06c90396072817f828e27320bec9cd02fb209c313417582ea274a05dc5770177163405dcc930177320405dc393017702ec14f409f8466027e2df809e82ef0c840f24175811a13b2091c67f024722d4091c8a90247048c3b1416b85aa16220b4c9b90c51058e0f781f882bf10f44ee415d855e0576121815d8b0a32ea01bc28d006f0a0c01b415b83e6056e0c0815b83060e220a9c90102a7239c0a9c8e902a723fc0a9c8fd02a7056c004c207001323ac004c9d1001305b4004c9b900130d6c004c1bf0013245c004c8e700131d6c004c06100132734004c1530013138c004c9c90013122c004c73500130494004415393a2054e47581538eb6054e0a9848a82b701840adc9cd02b7274c0adc6f302b70e040adc9470cd9054e093829882a31f640a8c7e70459053635389e48297274c0a5c9cd029725540a5c58302970f540a5c5b7029702540b9414796e6051e2c38b7080a33754028c32900a1029669c80a59a6202966a780a4828327740a0c303028309fc0a0c21904d904f66a6813d9a9604f63c78d3082432734090c5bb02432084090413792aa0f52099c2fd08f5028e1a380a38696028e05183a482630004098c9cd02630b3c098c287032104b603083e48253274c094c58502531e1402b405b8506016a091c3b30e1d04864e6812183e6048640b8758823f05e40cc40f993b603e66a080f98ea2048a05ec59b017b0acc05ec245017b309405ec2a1017b2fc405ecc07017b308405ec29f017b321c05ec577017b163405ecc91017b320c05ec29b017b02e405e40498512012616b804880af32e402bc59b00af0acc02bc24500af015c07ccc2501f30a8407ccc8b01f32fc407ccc0701f3308407cc29f01f3321c07cc59101f30b9407cc23901f3102c07cc59901f3002c07ccc8101f3163407cc2e101f308dc07ccd3b01f3165407cc0c501f3274407ccc9301f302e407cc2b501f3026c07c411d8686273a08ac675022b273c08ac3350759044e0fe807a820b1afc4f1410185061dd207fc2af01ff0b6430740fd8a121e0207ac0f5139903ee1f7834881eb14b4366401f8c02056a00cc0190c69007600f801d803a09b2079ca03032d03c63ad80f1894e0672067c0cf032903ae04b819481bb048409640d9939a036641680d98a3216d2068c9cd01a320741f6404989ee01260248376804f2734013c13f004f0514013c5090eb1004e4e480138072004e00980268197273c065c4eb0cb9031669d82e8817f16f405fc135069902f62e082b88177308405dc64d181102d627d80b58c5602d611389da80c30004030c061016b278c4754061939e0186000806180c202d61c780b5871602d61c680b593b602d625c80b585b6159a04fc525013f0de404fcc93013f0a6c04fc393049d016e02d877480c30004030c06111d5022e16d83a080c31e1c3ad405193222792025c449009714ec1a64001812200063ad800180960006093800180a20006000878680a30004028c08913c5012e3ad8190804b1114012c0c50891006645e8019877203c2000c0910003273c000c09f00031204000c05100030094000c9cf0003022c000c00100330c3c00cc061003322a400cc8bf003322d400cc5e30033276c00cc06b0033012c00cc5df00331e2c00c4061800201860408061861e018631a8061853201863c5806180c2))) (q (ReplayFast.packedGroup 6 0x3e4f1800f801e023e4f2808f91ce023e04780cd819a03564dc80d582a60152066c9e5019b250c066c18b019b063c066c71b019b26e4066c153019b070c066c4e5019b2374066408f93ca023e06a808f81b6023e4f1808f91ce023e38d808f8056023e0a9808f8ef2023e4e9808f928e023e219808f8aa6023e4f2808f93c6023e0a9808f8056023e06a808f80c2023e4e6808f8baa023e3bc808f93a6023e4a3808f91d2023e38d808f8ba2023e4dc808f8342023e13a808f811e03760a580dd81ba03b631d80ed867203b60ac80ed867a03b611689c881bb048c4e940db93c6036e4dc80db82a6015206ac9e501ab274406ac0d501b7036c06ec06101bb273406ec5d501bb1c6c06ec5d101bb278c06ec9b901bb239c06ec9e501bb278c06ec9d101bb240406ec9cd01bb1d6c06ec8eb01bb0374076c92701db2744076c23f01db0d94076c17901db0ce4076c287033103764f180dd93a2037648080dd8c76037645f80dd86ba03762f180dd86ca03764ed80dd873a1dc206dc9e301b7274406dc90101b726e402a40d593ca03564f180d59202035600780d58e3603564dc80d5831e03560c380d5831603564a180d58386035627280d5885a035602a80cd80c203364e680cd8baa033601580cd937203360d080cd82c603361a080cd868e033623c83f8801f2794007c71b001f278c007c9b9001f0354007c9d1001f2404007c36b001f278c007c061001f2734007c5d5001f0354007c71b001f26e4007c9e5001f278c007c9d1001f2404007c483001f1d6c007c8eb001f23a4007c0cd001f10bc007c1f9001f1914007c8a1001f18ec007c00f01b7239406dc2dd01b70a1c06dc28d01b7064406dc34901b7027418f40cd93c603364f280cd93a2033648080cd831a033608880cd819a199a06ac9e501ab1c6c06ac02b01ab018406ac9cd01ab239c06ac15301ab1de406ac9d301ab251c06ac43301ab10bc06ac8d701ab234c06ac11701ab279406ac9d301ab251c06ac38101ab1a1406ac5930cdd03364f180cd93a2033648080cd8906033606e81f8818709fc061c4d501870c0c0bb40af939e02be2f9826481470044051c59b01470acc051c09b014708cc051c1ff01473094051c2a10147322c051c0c301473024051cc2101470a7c051cc8701471644051c2e5014708e4051c40b01471664051c00b01470ae4051c29b0147320c051c58d01470b84051c237014734ec051c59501470314051c09f014703fc051c0c301470ae4051c29b01470a94051c1fb01470e4c64940918492024632680918572024614d8091854a0572039c073042d022e26484b880ff085c039c02b042101c63628790805700ac4e74041858e010620c844e80571d6c015c19f005700ac020c9b90083278c020c0890f0d00ae0cf802b80c200ae4e6802b8eb600ae0b3802b80560106020804786aa011e215804793ba011e3c380478922011e14c80478bea17b2020c061008301040e040438d1618d2020c9cd008310ac020c9dd0083068c020c041008704b4021c09100870b6c064404185b6010614187708057028c015c19f00570184015c9cd005710ac015c9dd00571d6c015c16700570824015c9e30057010c015c2830057011c015c9c9005700ac020c3b100830104038c07100e71244039c09700e71dc4039c08b00e70644039c19700e70b34039c05500e70464039c73b00e7081c039c15301b501c60b38071814601c64f18071841201c60cf80718eb601c6015807180c201c64e68071885601c64ee8071808e01c64e48071808201c64ed807187d201c613e82d68083067c359402b80c200ae4e6802b808600ae023802b939200ae4f1802b853200ae359802b80c200ae4e6802b93c600ae215802b93ba00ae141802b808e00ae4e4802b814200ae038802b8dca00ae032802b80fe00ae248802b93b600ae10e802b828200ae039802b857a00ae30c802b83ca00ae0158041808209e2039c9c900e7276c039c21d00e70a0c039c9e300e70dc4039c25300e701cc057c619015f0794057c02b015f010413c402f939200be04b802f85ae00be015802f805e035203fc7af00ff126403fc77100ff276c03fc9d100ff015403fc6b10dcd01c60238071939201c6215807193ba01c62e88071812e01c60d1807180e201fe069807f8e0601fe0188278808f138c14c40438532010e0308043939a010e2ea80438dca010e096804393c6010e215804393ba010e27180439392010e1e880438086011e16780478346011e0648047868a011e023807f876201fe4be807f87ae01fe286807f823201fe0578054808f034c023c071008f0324023c9e3008f2724023c3d1008f0194023c45f008f011c03fc9db00ff22fc03fc27900ff0f5c03fc63b00ff1cec03fc4a700ff046403fc20700ff049406d40479392011e032804793ba011e10e804780fe1cf2021c67b0087138c021c9c9008704b4021c9e3008710ac021c9dd00871244021c9db00870a24021c043008f011c066c50d0d51011e4f180478cf6011e023866680db0e14115404791ce011e474804792fa011e0ee80478336011e0ef804793a2011e0368047808e03364f280cd871e03361158104808710ac021c9dd00871244021c9db00870874021c12d00870eac021c3b10087199c021c97d008723a4021c8e700871434021c1df0087) (q (ReplayFast.packedGroup 6 0x44e08989e482170674085416b8c3213fa0b4c8e70bc1037637a89d0819308c40b4404380ca010e0cd80438372010e4e4804393ba010e1418442805706e4015c9dd00570d4c015c3b303b5003e4ed800f843a003e01d800f84fe003e16b824a8013150c004c0470013278c004c9b900131d6c004c9cf001305ac004c009001f274c007c6c3001f273c007c1dd001f2724007c0dd001f011c007c7af001f276c007c0af001f278c007c667001f010c007c6e7001f193c007c055001f06d4007c8e703f1002606e8009939e00260b5800983ba00264e48009812e0026023800993c600260fd8009824e002635980098f5e0026064800993b6002602a80098dce0026023800993c60026004800f8056003e358800f801e0a520fdc09703f706443ad416b939e05ae0b581fb83ba27220b5c20902d7025c0b5c1910eb505a618683e682b3066c0fd40d5871e0352015c72d005700ac17940c78bd6277204ec9cf013b17f40e3407f857201fe00d825280eb06e41d640478eb6011e16d804782d2011e03a8047939e011e3618047808e01fe03f809d807a032203fc9cf00ff05a403fc75b00ff1b0c03fc1c700ff277403fc63500ff0a6403fc07f013b066c3c1407f871e01fe45f80c680eb01d403fc12700ff025c03fc9c900ff273c03fc19b053101d61368075812e01d64e48075813a01d60b4807585b601d63ad8075840201d61378075840a01d603f8075840601d6396807582b201d6044807582d601d60638075889e01d603a826b808609ae26e826b93b609ae03e84de840b1d6c102c295040b0bcc102c20504d705640b5c16902d70b6c0b5c08902d705ac135426f82d209be4dc826f818e09be4e7826f871e09be1c5826f8952276a100c097040308044e4426d812e09b64e4826d8bfe273a135c9db04d7010c063426786a6099e0ed89da84cb047432e41698eb605a60b4826585b6099606e8265867a09960ee89c8808722fc0214263920a076209bc9d3026f044409b425d833209760cb825d940609760ee89c884b3030412cc1dd1391095e0cd89c881e71984079c6df038103063ad80c18d2e02d608f80b582f203ca048c0c10123024405a4047808e02d20bec3af01690186030817c8147030405141a3834602d204fc0c1013d095621580b481d703ac05a40bb818202ea0a8c06102a103f607e80b481cf039c05a402780c2009a06cc06101b1032e06580b48243018409040f580c203d2068c06101a102f606080bc82530304094c1290169015e0608056828f051c05a4045808a02d2129c0c10c9908ce060823284a30304159424f88c602d2126c6a90169092615580b484870184142424180c2135a11fc2f7016908e635c80b4846f0184218422f80c2189a116c0610e5108ae28380b4844f1db405a422380c208b210fc06107e508660308758842f190405a421580c216d2107c5850169082614380b48403182c05a41ff8a7202d20fec6f10169042e030810a83f7018434441f58afe02d20f7c6a5016907a6030868683cf018433e404d818201320efc5010169077629c80b483b714a405a41d98a5a02d20e9c0610875074621380b4838f10ac05a415780c2055a0e2c0610b75070e1cb80b4838301842db41bb94c602d20dcc4eb0169069e40b80b4834b209405a41a1903a02d20cfc82f0169067641380b48337138c05a418f8b9e02d20bbc5190169057e53480b482bb174c05a41598baa02d20a9c5a70169052e2e880b48283299405a41318a2a02d2096c5810169048e2bd80b4823b164c05a41178b3e02d2088c583016904162be80b481ff018423440f180c216e206bc827016900ae01580d78dda035e37d80d793a6035e06b89e481db05c40cb40dd816a03761e380dd816a037606e80ed8ba2069a011c0b50047209c01140dd816a037601583c681b7043c06dc1070cf1035613d89da819b0184066c0b5019b0254066c4dd019b0fd42db40c78eb61e1a060c061171502d603089cc810f13ec043408f83c601ca043c4b3010f02d416140378f3600de27080378bb213ca00cc48b0033280c263400191d600060008019939e006601b80198eb6006600c80878d0e021e3d989c8803323ac00cc03700330064043c75b010f2774043c9cf010f0004043c9cd010f0a1c043c283010f1bbc043c0c7032101261a3804981820d2a01bc8eb006f00dc024c9cf00931d6c024c049010f04c4043c8eb010f29f4043c9cf010f1cb4043c001010f2734043c75b010f0064043c9dd010f1b14043c287010f0a0c043c3d7010f0274043c2050695012647580498eb601260968130806f00dc024ca7d021100de4e7803791d600de3ad803792ee04c200cc8eb00331d6c00cc9cf0033000400cc9cd003320bc098400f939e003e030800f939a003e007801993c600664dc80198056006638d8019811e00660308019939a00662ea80198ba20066015801980e6006600c803793b600de01b804987ae01260648049824e068a00cc0610033273400cc5d50033174400cc04900330a2400cc60900330d2400cc7710033272400cc5ff0033123c00cc03d003318d400cc0190ce100de04b8037810e00de04e8037939200de2518037806e0d22047c9e3011f035c047c9d3011f239c047c2dd011f0b5c047c9db011f0e6c047c9d1011f0cbc047c053011f164c363400f939e) (ReplayFast.packedGroup 6 0x4a04cc09d013302644e7409d801202760cf809d8c4a02764e7809d83f602760e3809d83ba027613e809d8eb6027612f809d81ca272204cc009013304dc04cc1b90133067c04cc2110133071c04cc09d0133077404cc6af0133049c04cc6010133272404cc0fb01331d6c04cc259013302640f3c38f03cf08240f3c44503cf14fc0f3c4f50e4903ee00480fb8c4a03ee42f80fb934603ee4f180fb879203ee20180e5814e039622280e5863e03ea04cc009013304dc04cc1dd0133272404cc6010133084404cc0330133197404cc75b013325cc04cc25f0133079c04cc0a70133218404cc31f01330d2404cc28901330264072c9db01cb04ac072c68b0c6d0246368851280ff04ec03fc2af00ff024403fc2a500ff058403fc29b00ff039403f41e1917e0a1a0afc13b053905460af815187a2054612b8150837f049411a40cf93ca033e4d680ce834723a410c418193ba0606184843e82e738fc0b9c0471c8105c6207821a82df150c63c41538446054e0af821e8277002467841378012275207bc0f7043104ce1228133867604ce64481338b1e04ce2c88133992604ce6428133872604ce150813397e209ea098c9d3026307bc1ea40e393ba038e09980e385fa09c2066c9cf019b06e4066c1a5019b1974066c6df049902260bc80898dae0332023c9cf008f1d6c023c04701130b6c044c68b01131b0c044c0890345011e02380e393aa038e3ad80e39252038e10580e382ce038e36186348197067c065c0cb01c7071c071c1fb01c71b7c071c0f301c7050413f408193a602064a68081850a020608b81fa807b1d6c01ec009007b275401ec65b007b0b6c01ec9e3007b150c01ec625007b1b0c01ec081007b038c01ec2cd007b0b0401ec087007b1dec01ec0f5007b00f4098c3a5026313740df40f585f21d4a071c49101c7276c16b40cf8286033e09c80cf828a033e4f280cf928e0532047c947049d01e607a807981fa01e60dc8236809f0a3413b404182a62792002c543000b0024002c00500831a4c4e9400580820016002804f82e2013e4e7804f8342013e088804f8eb60332020c041009f0024027c693009f274c027c1b5009f273c027c04f00f3272403cc19b00f301e4047c407011f0684047c173011f0254047c131011f0b4c047c181011f033c047c1270531013e03c804f81c6013e11489dc800b0014027c1e5009f013c047c9c9026d013e4e7804f8012013e4ea804f8336013e027808f811e274a09bc1370277274c09dc0190eb5013e088804f8342013e03c804f82e6013e078804f812a013e0a0804e826f010409bc75b026f06d406f40b1939e02c609d80cc8083273c020c1e10083274c020c111008301e4020c40300830024020c9d500830014020c1a100830334020c171008305bc020c13700832794020c26b0083106c020c041016104de4e7813780f204de201813783c204de4e98137822204de004813793aa04de0d08137819a04de0bc8137826e0a46357807284d70e0c135c37b04d707dc135c9e504d7106c135c1ed0f61078600481e1811e275203cc00900f301e40f0c26b13a5070e0d081c39346070e4a2897c834f17fc0d3c441034f12ec0f0415391fa054e46b84b480f3278c03cc079036903360cb80cd8332033604a80cd9406033612b81c080f301e4066c9e5019b038c066c9dd019b0014066c75b019b03340a9c36102a70e942f5413b939e04ee0cb813b833204ee093813b838604ee0a98298819b069c066c009019b2754066c955019b273c066c111019b033409dc19702771a6c09dc6af00e5033600280cd8276033604b80cd84ae0332135c08f13a9070e04a81c3940609aa03cc00900f105ce08881c081c70024071c9cf01c706e4071c0e302e702540b9c29102e7274c0b9c0d102e727540b9c75502e708ac0b940e3939e038e0dc80e381c6070a149c03b052711dc22340f5822203d2148c0090d250806100863e838700240e1c69313a5027e5ff809e81eb06e407ac14301eb052407ac1c301eb04ec07ac0f5052305040e0428f8806278a0a5c14b0c490a1e4ed82878766153a109c00904250a164e982858c9e0a164a6864884ff06e413fc19f01e109f64d3824c84f7301c613427985b609e64f188ea8193140c064427383060712137c59504df1714137c78f1a7109b60f6807282a30544136c3d1139109ae12b80fe82c30584135c0b913a108c604a823184be0a62056c0ad0cb903d60dc80f4810f22fc043c9db010f0b5c043c8bf010f276c043c231010f059c043c9cf010f0804043c08704d700f4135c03b04d71c8c31f424b939e092e0dc8114810f0e3c043c8a9010f273c043c1dd010f2724043c0d5010f2774043c1c7010f032c043c19f010f06e4043c0870669035645f80d4846300244ea41e183c218fa0d2c1b9034b06940784209871e08264548209915608264ed820593c6081616a844484070a64101c8bf0407066c101c9c9040706e4101c9dd04070e3c00741e1840207864f181e18806078610081e193c607861c781e1888a0b6a06ec39301b9021e0f08086840322fc100c62304030e3c0d1c9db03470b5c0d1c2990347071c0d1c1a30403066c100c9dd040309f44e441f1939e07c60cd829882cb05940f8c1f1041907ee53e897c836b29f412440e38342038e08881c081930bb4064c0e30191)))) (q (q (ReplayFast.packedGroup 6 0xae4e9802b856e00ae2a1802b8eb600ae4e7802b84da00ae4ee802b861200ae23d802b80e600ae0e4825c8053088c4f2402593a20096002802582da00960f9802580ee1aaa010c021004b0094014c9db00531324014c75b005322fc014c295005315041514025804a00a63ad8029856e00a6014802b939200ae09285d68053273c014c02500530adc014c02900570e14015c7310057059c0d34025804a00ae4e4802b939e00ae15481a68053150c0144025804a00ae2a180298eb600a6010802992ee00a64e78029805600a64e78029853200a632e80298c9e00a619a80298c0200a60578029846200a607f8029816200a601f80298c9e00a6108802981e600a60f685e0804b0094014c029006f277401bc3090ead00a64e780298eb600a636182b2804b0084012c0250053049c014c029006f22d401bc8a90c2900a64e7802982ba00a60218029834a00a60968029806e00a603c8029837200a6014804b804a012e08d804b8232012e093804b8042012e3fa804b856e012e025804f8546013e333804f822a013e31e804f896e013e2a5804f8c86013e482804f836e0f62025c21300971cbc025c29100970f0406740438052010e0bb8043804a010e08c8043824e010e0ae80438042010e4e780438eb6010e15b804393ba010e140804381ae010e021804b80ca012e078804b83b2012e025804f87fa013e209804f8782013e101804f85762792025c9dd00970a04025c37d009707dc025c04b009f0c2413b404b84d2012e074847a80870adc0c04029939e00a60158068804b00a4012c0d7004900a63ad823e804b273c012c02b045d00860108025804a00a60a580298eb600a615b802984f200a62228029871e00a60aa8029939e00a62fe8029811600a6133829880430094010c23700430a9c010c15d00431d6c010c2b70043273c010c1dd00430084014c25d0053073c014c9c90053193c014c179005300a4021c47b00871434021c3d500870474021c29900871804021c3350087097c021c209009500a64e780298eb600a61a9802985321b0a012c9cf004b0094014c46d02f900963ad80258f0e0096012802993ca00a6010802980e200a632780298eb600a62a18029811200a615b802983d200a64e48029804e00a60278029811a00a610a8029848600a60ed802993ba00a64ed8029841600a6014804393a2010e06f804380860246141809181c603b2046c2b7011b1d6c046c47b011b150c046c095011b05dc046c23f011b089c046c555011b06fc046c119011b0754046c091011b0234049c9d101270ea4049c70501270444192408d8a86023606f808d811a03b2048c459012308640fb408d83ea02360b8808d838e2772038c75b00e3150c038c08900e307a4038c9c900e3009c038c35300e30be4038c30500e301c4046c0f1011b0364046c0d1011b03f4046c6d1011b0884046c0ed064900963ad8025856e00961148025807a00964e8802588920096012808d843e0236103808d8a860236010808d81ea0236046809183d2024604480919392024630c8091832202460df8091823202460fb809188a2024623d809186a60246038809181a20246078809181ce0242046c03d011b1b14046c47b011b0674046c19f011b11f4046c34f011b0a0c4ee404f939e013e3ad804f8d821b0a025c0210097029c025c08d0097063c025c12300971d6c025c2b7009711ec025c04b009f0b74027c4f1009f086c027c9db009f1864027c4c9009f024c027c0b3009f075c027c04f0c4103b630c80ed81da0792034c15d00d3035c10a40218cce00862fe8021846e00861478021804201a60e58069832e01a60cc8069940601a6093806983e22722010c2b700430084034c1270ccd00861488021851e00860c880218332008608f8021804201a631c806989b201a6286806993ca01a623d8069807a01a607a806980d20af610f81e4839f09b40e7c1cf0f7903fe4e780ff8cba03fe11880fe816305e4058c6d7016103fe15380ff8da203fa15dc7e1057723fc02342b787660ade4ee82b784da273a0afcd5902bd0a9634582a58e1618d212bc2a504ad0ace0dc829884db071c136c6c30eb504de13681368013002423a421180120842106c0090d2505ce1718136822705cc08941658012083209dc137027700240b24023804604da039c073026d028e09d80a2855f0024212410980120422094c13b0251015e09d805680f705cc03d42ad8276155a155c31d026d06ae0d581368067002401942a98012196a153c755026d0a8e3bd8136853b0024212429580120e62095c12b026d0a463578136851b002410842878c6604da142c009073109ee004810884e317bc09b404d82760132135c1730b59095e09d82ae83d707ac09b4251886a04da126c00908e907460e88136848300241cc41e383c604da0f6c1ed026d08de004821082cf059c09b42358fc208d648480468403080431a4229807a108a06dc0db13c9088e480804682b7240402340db81b6056a077c0ef139d087e10f8448808f011c31d421f8832278a10dc2bf13c508661bd89e284170e344f141f58596278a0f7c00503e901b61d8806c82e30c540b84037898a00da0f3c19f048103ee2bc80fb82e60c8a005c13b00170b9c00540e5827603962cc800a813b166c12840838276020a042c13b0a79004e4e48013810a) (q (ReplayFast.packedGroup 6 0x23a4027c019009f0a0c027c049009f0c0c027c31f009f01541b84043803e010e4f2804391d2010e47e80438316010e0c680438032010e14180438052010e4e9804382ca010e386804384a2010e0d5804382d2010e47080438092010e1fc80438d8a05fa013c9cf004f049c013c5ff004f0cd4013c9c9004f0da4013c65d004f025c013c1170a4d00664f28019803e00664d680198032009e0a280278272009e0a18027829a009e148828c803300a400cc019004f007c013c9cf004f2794013c9ad004f274c013c8e9004f239c013c1f3004f04d4013c005004f14ac11c4019804e0066014801993a6006609f8019829200664e780198032010e4e4804393ca010e00f8043935a010e153804382620302013c029004f04fc013c149004f007c013c19d004f009c021c29100e500a6014803a807f216c0f5403b806e00ee017803b85ba00ee4e7803b803e00ee01d803f82fa07ea01dc26d018d00de00f8037810e0a12017c9e5005f007c017c20d005f2744017c9a3006900a6014802e806b056c00f402f939e00be136802f93ca00be13e802f803e00be4f2802f805e00d64808035935a00d6023803593ba00d604381e0805f2744017c1e3051900a6014802f83c60a32014c01f00531fd4014c7f10053276c014c029005f2724017c097005f00ec12d4029803e00a6014802f85220a32014c7e700531f64014c9e500532744014c901005326b4014c0db005300a41c4402b833a068a014c8590053214c0e9402793a6009e4f28027935a009e0a68027828a03da00fc75b003f150c00fc1dd003f272400fc097003f064400fc127003f009c00fc01f005311b415240278352276a012c099004b02fc012c5bd004b0dbc4ee401f82ce090200dc9d30037273c00dc3810037099402940198336054a007c9d3001f0414007c6830751002e3ad800b8016003e2fd82048017273c005c2d7001700a4005c00b001f1fbc007c7e1001f0084007c1fd001f07ec007c2b1001f0594007c291001f0aac007c287001f09c4007c0fd001f07cc007c9d1001f003c00cc9d3003305cc00cc69100330d94473400f8fde003e3f0800f845a15a2005c167001700a4005c02100171fd4005c7e100171fbc005c00b001f1594007c2d7001f07f4007c927001f1d2c007c9c9001f0804007c127001f157c007c637001f29f4007c289001f0d24007c02b001f239c007c543001f25f4007c019001f006c007c9dd001f06e4007c0cb001f02b4007c9d3001f186c007401b80fa006e181801b8186006e4f2801b928e006e0b1801b9286006e4e9801b8c36006e09580248033000c00cc1f3003306d40ba400f80322742005c02900170b5c005c1670017249c005c74b00172724005ca7d00172464005c8e70017150c005c7ef00171f84005c7f500173784005cc310017003c005c01f0017090c005c9dd001735bc005c06d001707f4005c021001700bc005c1f3001705bc005c14700170274005cbff00170914005c0dd00172fc4005cc070017309c005c2a100173214005c13300170034005c33b00173224005c00b0037272400dce510037009c00dc97d0037071400dc9d3003732ec00dc1070037043400dc10f0037006400dc0ef0037020c00dc62d00370fac00dc51300371a3c00dc9d10037324400dc26f00370d9400dc01b006b014401ac07b006b15dc01ac1cd006b027c0af402f834200be139897c803f249c00fc021003f29f400fc7e1003f158400fc0fd003f152400fc005003f068400fc9d1003f25f400fc94b003d003e014800f8042003e3fd800f82ce003e493800f8e96003e4e4800f94fa003e3f0800f805e003e1f8800f93ba003a017c19f005f077c017c1b9005f09fc017c18302ad00a6014802f805e00d601b803593a600d60108035939e00d616b8035806a00fe023803f851200fe027803f80b200fe362803f80860a6201ac8a9006900de2a18037853a00de4f28037804200de0e1803784b200de12e803782da00da017c029005f273c017c9a3005f2794017c231005f0abc017402994fa00a64e78029837200a64ee80298a8600a60cd8029939200a616b8029807e00a600c802993a200a6157802981aa00a201fc021007f239c01fc8e9007f273c01fc543007f066c01fc9c9007f02d401fc9d3007f017c01fc1d9007f018401fc369007f019401fc2a7007f08dc01fc22b007f085c01fc3d5007f09c401f406593a601960108065834601960da80fc80c30b5c0fe405f93a6017e4e7805f8372017e4ee805f81d6017e4e7805f8042017e1b4805f91ce017e02f8061920a01861c08061866a199a02fc8e700bf273c02fc04700bf22a402fc38100bf0cd4333405980c20d1a027c141009f239c027c9cf009f0344027c0fd009f2414027c3810cb900be010802f934600be4f2802f939e00be4db802f851200be4e9802f85ae00be1a3802f83fa00be09d802f869200be190802f83f600be03e802f89ba00be027802f93ba00be02c802f833600be4e4802f805e1f0202cc7a70381013e4e7804f8372013e3d381e6805f00ec017c775005f0874017c303005f02a4017c02f009f017c027c059048d012e0ae804b833a012e013804b81fa0482021c8e900870da4021c1c10087098c19a403793a200de14e8037846e00de4f28037852200de474875c805705741a340218042) (ReplayFast.packedGroup 6 0x26dc004c8bf0013276c004c00b04f5001e0238a7c8007273c001c01f0007001c001c00b0007276c001c8bf0007004c001c0470007081c001c02900070094001c01f0007003c001c00b0007276c001c8bf00070924001c0cb00072774001c1010007000c004c1f3001308d40044013803e29f2004c9d1001307b40de40078052001e00f8007801e001e0128007803a001e65c80078652001e6f08007841e001e04e80078a86001e63c8007801a001e728800796b2001e017800793b6001e6a08007807e001e0188007939e001e61880078f0a001e00880079912001e07280078036001e4d1800780c6001e03d8007836a001e135800782c2001e04d80078466001e0038009832600263a88009802e002612980098b8600266128009981200261508009990a00262c88009817600260418009810a0026062800980de002607c8009855a00262cb8009856a002604f8009992200260b38008800f003c003c1ff000f273c003c785000f30c4003c329000f3784003c20f000f150c003cc79000f0cd4003c075000f1724003c9dd000f001c009c10100270a0c009c0150027028c009cbff0027059c009c045002706b4009c013067d006e00f801b801e006e012801b803a006e65c801b8a86006e63c801b801a006e018801b939e006e3c2801b9862006e008801b9912006e072801b841e006e04e801b807e006e473801b886e006e00b801b984a006e150801b990a006e2c8801b8106006e137801b879a006e710801b805e006e4ed801b917e006e6a0801b96b2006e014801b8652006e6f0801b9ca2006e00d802d97fe00b605e802d810a00b6062802d80de00b6124802d815e00b60b0802d83f200b604d802d8ea200b6129802d813e00b669a802d857200b62cb802d9a9600b614d802d855a00b66b3802d81f200b6698802d814a00b607d802d9a8e00b603d802d847a00b66b1802d806a00b6177802d805a00e6649803984ae100200dc01f0037239c00dc00f0037000400dc1670037093400dc1650037274400dc2910037011c00dc907003500c601f8031803e00c6017803193b600c645f8031801e00c601280318a8600c64da80318eb600c6473803183fe00c60578031939200c60fc8031812e00c60208031808a00c601c8031832a00c6069803180620126080804993ba012612a80498f2e012609780498c5e019a020c01f008300bc020c9db008300fc020c9cf0083239c020c1ff00832724020c09700831d6c020c9b5008308dc020c25f008304ac373403f805200fe012803f803a00fe01d8027803e009e3ad8027936a009e4a680278316009e0c380278a86009e4e780278702009e2e480278d8e009e013803f8102274201dc1870077062c01dc5f10077253401dcb59007732e401dc01f0077003c01dc3290077378401dc20f0077150c01dcc790077394401dc9cf007730c401dc3810077197401dc1fb007706d401dc1bb0077066c01dc1170077020401dc6c50077058401dc9dd0077191c01dc3b70077040401dc05b00770a4401dc1bd0077005401dcbff0077123401dc0a300f500be3d7802f83ba2722014c01f11d100964e9801d853a003a00cc2af001f003c00cc9e50033006400ec94713a5006601b8019805e006600c801d801e007600f801d924a00764b681088033003c00cc50d0033279400cc01f00331f8400cc56900331fbc00cc563003315ac00cc001003318dc00cc9a30033250c00cc96b0033239c00cc365003304ac00cc1c5003307bc4e8400f93ca003e00f800f939e003e00780198f0a00664e98019807600664d68019982e006660c80198caa0066325801986ba00660178019807e01ca007c9cf001f00dc007c00f0033277400cc1c700331d6c361400f93ca003e00f800f9346003e00f800f939e003e014800f8a86003e4e9800f93ca003e00e800f8eb6003e473800f801e00661c0801980320096480802593a2009601386668033007400cc01f0033239c00cc0290033274c00cc9cf0033003c00cc38100331d6c00cc54300330064012c3ff004b2744012c0270b91006600e8019803e00664f2801991d2006600c80258506009602480258d8a07ea007c05d001f0074007ce51001f09ac007c01f001f2794007c8e9001f0064007c029001f274c007c8fd001f0104007c9d1001f003c012c3ff004b0154012401d803200764e7801d80520076141801d8a8600764e9801d93ca00761d9801d861200762f5801d85ba007601a801d93a20076027801d8496007600e8051939201460cd80518bfe0f2a00ec06b003b008400ec0a1003b05ac00ec01d0931013e00c804f803e013e039804f8522013e184804f8506013e4f2804f835e013e47480488087002c05b40418052010665c80419862010600880418816010600c804182de0106644804181ca01064e98041841e010604e80418326010600b8041984a01061508041990a01062c8804181060106137804197e201064f28041830a01060c680418bce010600f804191fa01066f08041939e0106021804182ce01065ff8041980e01066108041853e010664080418b1a01060428041809e01066ea80418082014625a805187fe01467108051836201466498051847601466958051856a014609480519a6a0146156805196b2014609e8051801601466a080a4809f007c027c9e5009f))) (q (ReplayFast.packedGroup 4 0x23a4000c00700030024000c01300032744000cc9300030014000c0b90003273c000cc3100030064000c78500030da4000c011000332e4000c43700033224000c0e50003005c000cbf10003163c000cc250003020c000c2a1000309bc000cc85000315dc000c08500030314000c06f00030054000c02300030004005c0cd001705ec005c99300172ffc005c9dd001735bc005c1d9001707cc005c159001700ac005c07b0017301c005c04b00172724005c10300170ad4005cb5900170fac005c2ad001701fc005c04d00170624005c0e10017359c005c1130017358c005c29700170984005c00b019100560018015801e0056009801593a200560f681d08027007c009c003002726dc009c0250027001c009c9070027239c009c19d0027273c009c36900270cd4009c3810ccd0026009800980122742009c0070027007c009c003002726dc009c8e700270674009c0250027241c009c0af05f50026004801383ba2722004c00f001307b4004c0070013081c004c0090027007c009c003002726dc009c8e700271d6c009c0250027150c009c09700271c74009c08f0027093c009c50d002702bc009c0130621001e0048007800e007a009c00f00271054009c60700270f84009c3db00270f04009c22513b5002e1498d408013007c004c0030013) (q (ReplayFast.packedGroup 3 0xa74002c001000b053c002c005000f10dc003c927000f274c003c9cf000f1e14003cc31000f2d64003c20f000f0ca4003cde1000f0b74003c543000f31e4003ce51000f2ffc003c339000f0d94003c28b000f015c003c0ab000f02bc003c1ff000f0404003c1f9000f2724003c9dd000f06cc003c609000f067c003c9db000f09d4003c12f00f500164e98005804e00ea001c0010007007c001c9b700070f44001c9c90007000c002c9d3000b042c002c9cf000b09240a84003853a003a000c543000331e4000c00d00033944000c00f0003007c000c0250003083c000c09d0003000c000c9b700030674000c8e70003) (ReplayFast.packedGroup 2 0x4001c0210007003c001c073000700dc001c13700070abc001c9d10007274c001c0330007273c001c03d00070ce4001c61b0007092c001c9dd00070c24001c41d00071214001c4fd082100060008003803e000e0218003803e000e53e8003800600160b382408007007c001c8e70007000c002c00f000b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2020100000000000110102000000000100020002000000001120100102000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2020100000000000110102000000000100020002000000001120100102000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2020100000000000110102000000000100020002000000001120100102000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 32, 44, 53, 56, 60, 97, 113, 128, 169, 176, 184, 188, 236, 245, 253] 0x2020100000000000110102000000000100020002000000001120100102000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 16 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ false
    have hv : Q7.OrbitH7.ext p d 122 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
