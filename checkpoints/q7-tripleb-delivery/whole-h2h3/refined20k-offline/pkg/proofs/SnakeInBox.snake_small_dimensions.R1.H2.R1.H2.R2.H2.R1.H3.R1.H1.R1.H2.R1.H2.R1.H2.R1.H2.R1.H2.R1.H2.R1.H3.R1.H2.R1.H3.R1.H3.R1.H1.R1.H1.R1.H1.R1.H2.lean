import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be33c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c48821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e639c728e3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x72064)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc05792f0)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc31853) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744a815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1da3ac728e3)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x18628c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xcf597242)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c48851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16625c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1f22e45a839) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23646b859)) (.fork (leaf 0x1021f43a86d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc758730c)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11b806)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x132834))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc53837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x102169) (leaf 0xd65a5348)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc3d802fe)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x13623445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xd2d9e33a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x16a2744a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1de39c678c7)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043f87d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x420740c815)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744681d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xcb58f240)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x87)) (.fork (leaf 0x1d62ec5582b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023846f8a1)) (.fork (leaf 0x10f18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12581a)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3582f) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14224447889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e42c839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11e88c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc29833) (leaf 0x129822))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1131a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb155b2b4)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd159b244)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d2394718a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x107163) (leaf 0x120890)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023fc7c881)) (.fork (leaf 0x1762b45582b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb956b236)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2dc53897) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141852))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd85a9248)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d639c71863)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da394568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23646b859)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1101b1) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11f88e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ba3646a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722c454889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb5563234)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd4da2246)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1f63ac6d8cb)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcd593242)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5702e)) (.fork (leaf 0x1da2b44682d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11d80a)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2023846c8d1)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x11018f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43a859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x79072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276))) (.fork (.fork (leaf 0x10815f) (leaf 0xc157b2f4)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635c69853)) (.fork (leaf 0xf61cc31833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10d1a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de3ac738e3)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1161ed)) (.fork (leaf 0x17e2844f897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122894)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1101d1)) (.fork (leaf 0x10716f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1a626c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2ec5a8b3)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc8589310)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb8569236)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x124898)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x16228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822e45a899) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x3603c0600b115c2b054030) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc4d82302)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb4561234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13623c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x114a27)) (.fork (leaf 0x13e25c4781f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x123896)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f636c6985b)) (.fork (leaf 0x2022043e841) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x121812)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4f01e)) (.fork (leaf 0x1da2c45688d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbd5732e4)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023846e8d1)) (.fork (leaf 0x11718d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xdb5af24a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc357f23c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61ec39833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1d239c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb255d2b8)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde19c17827)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd1d9c336)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2644a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3946a8c5)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2544681d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xca58d240)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x103175) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x85)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xba16c2a853)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xd95ab248)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629c51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0x13625449883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c64859)) (.fork (leaf 0x104a07) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc6d8623e)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x10ea1b)) (.fork (leaf 0x1d22e454889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6565234)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba15426845)) (.fork (leaf 0x17e2e45b837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xd5da4246)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c69893)) (.fork (leaf 0xf61dc39833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14624c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2d459895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xce595242)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xbf57723a)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x202384688a1)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce394718c3)) (.fork (leaf 0x10d18f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43a869) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1762744d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc0d7a2f2)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14227c4d88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x122814)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x10116f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102139) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e63ac71863)) (.fork (leaf 0x16626c49883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a85d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744a81d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc7d8830e)) (leaf 0x1181c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb7d68236)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x124818)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a224446889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11620c05803)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10d19b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc4581300)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea35469895)) (.fork (leaf 0x1e61cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622a452889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11a804)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1141dd)) (.fork (leaf 0x19623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x123816)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0xf61d439833) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043e871) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xcbd9031e)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4e01c)) (.fork (leaf 0x1622b45288d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbcd722e2)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023846e8d9)) (.fork (leaf 0x11318d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x16e29c4b837) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12589a)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744c821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc2d7e23c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e61ec39853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3a473867)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23746a89d)) (.fork (leaf 0x19226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd1d9c244)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc9d8c240)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x102175) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5)) (.fork (leaf 0x1d62b45588b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc53837) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd8daa248)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722d454839) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12222408809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc658523e)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109145) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d22c454889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb5d64234)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x19626c45883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd55a3246)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722d4598a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xcdd94242)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1762744d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11d88a)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce39471863)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43a839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1101a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3a473867)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd0d9a244)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x120810)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0x107147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb8d6a236)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2cc53837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xd7da8248)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x10e1b1) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11f80e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0x102145) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd45a1246)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a25449815) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1de3ac678cb)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x121892)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5602c)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4e89b) (leaf 0x125643274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbdd742e6)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023846e8a1)) (.fork (leaf 0x13e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc35863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f899) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdbdb024a)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc54839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b448831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc357f2fc)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe618c29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb2d5e2ba)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x11e23445883) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xd259d338)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae35469853)) (.fork (leaf 0xee1d439863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1be35c678c7)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xcad8e240)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x108175) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbbd702de)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x116a2b)) (.fork (leaf 0x10e18d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x107151) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2dc4b837) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4e891) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xd9dac248)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e234467851)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722d44c839) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d875) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xc758723e)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x110a1f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd5da4346)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xced96242)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbfd782ee)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f891) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbec53a42f190860bc217dc5df161e178217ac8dd11090bc6420812c83a3074453c40f981da03e409b42e781de04da171ca21144e2a42163c7b110090b164428b3d10fd085668682151a1d095e12b8a7e858711645424285850a09fc0954085810a150c53f42b794f20594206818684db0a44136410790fa041c44142b382ca0f0a157c7b510f90a864428b331105072e0e58a78853f1f6c4e6880484f716e4539427988f2115213bc47d146e29f2138c88d04e109d61b2834d04e70bf417f812a84af095c4348271912204da137c5bd14e509b6144812a84d711e423d86fc84c720a4416812c84b729f41078acf041509661b28a7284af29fc432810b10d1095623386ca849b29cc122836f0256093c152424785ea0bc4095424594e60dbc121c07f01b50906539836f010a036a11fc2fb05f204aa11ec2d505b604d211dcf131e4506460c88d6e847306446b64237832235aa119c1911ad108be0c88d6682ab0554640422582aa31fa111c15518f908860aa8c7a842f055463c416982d231ca109c16918e108460b48c6e83fb05a463641fb82d231aa0b6c16d18a907d60b68c5283e705b462841f182da313a0f7c16d189907b60058c4483cb063c5f641c7831e2faa0e2c18f17d1070e0c78be6838305d45e5417b82f62eea0dfc17b177105f60be8bac832705f45d54171973a064c0b88b8e837b064c5c541bb94da1e6a0dcca710a0106de53684ea835329bc131414f94d6053a02aca6f00a9069e3cc8a80834b1ee44aa41a386be0d320ccc5fd0bfe2a420cbc13b0a6a20cc29441919ac600046b24187838e29e20bcc07f00f105de48f8921025905ce5e18bc502df150453d416d989204f4625416998ce31a40b3ca7902ce05a453e863f150505ae62b8ac918b1055663a814118ed02be61a8c33180e2b14604400b801630bc60e400b832e02bc0c78bef03122f840c38bd102f62f040b6816b02de05cc0bb815500163c8478f8b508017002c5af415582aa2db20bbc17716ed05ce0b98b8482df05bc5ca416b82d62e920b6c179176502be0c7818902ea05ec0be8c03180a2fcc5f68bdd17be2f545e68bbb175a06440b8816d171a2e3c5c48b7d015e2dea0c8cb9d173206420cbc18f031205d460c8c1b180e30240ca8bff17da2f7c5e58bc3156a2f120cacc09180e2fc455f8bf28327064c5bc813916f5064e0b68b7c8323172c53a418f97c604fc5f2418982ea061c5e741758312063c0ba817102da2e7c5d08b99171a2e3c5c48b7d015a2dea0c7c17d175d06260bd8bbc830f061c0be81791761061e0bd8bbe82fb2e9c0018ba882f72ed409d8bb682f305ac0ba8ba282d705bc0b58b9282df05cc0b78b8282e705dc0b98b7482ef05dc0bc8f1f1e3a2d3a0bcc00b16b905de0aa8b6a82eb05ac0b88b9082d705bc0b58b8082df05cc0b78b7282e705cc0ba8f1d1e362d320bac00b16b505ce0aa8b6882e305ac0b68b7e82d705bc0b58b7082df05bc0b88f1b1e322d2a0b8c00b16b105be0aa8b6682db05ac5b7816d02de3c5c78a8b4682df002c5aa416d82aa2d8a0b5c16b02da3c6478b8b4882db002c5ab416b96ca05565378b60801729ac5a9400980122bfc005415380122bf4005414d80122bec005414580122be4005414380122bcc005400780122b6c0054005800a2a840034141800a2a7c003413f800a2a740034003800a2a6c003400180022a64001413d80022a5c001413b80022a54001413980022a4c001413794e229b4546413594de29ac545412d94da29c4544412b94d629bc543412594ca002a091ca610015048651c800a823f277c005411d91fa002a08dc8fb0015046647c800a822f23dc005411591ea002a089c8f300150446478800a821f1f2c003410d8f8e001a085c7c5000d04263e18006820f1efc00341058f1a000a081c78b000504063c1800a81ff1df400540fd8cba001a07dc657000d03e632a800681ef194400340f58c9e001a079c61d000503c62b7800681df15b400340ed8ad6001a075c569000d03a62b3800681cf159400340e58ac6001a06bc561000d03562af800681a7157400340d18a2e001a067c515000d033628980068197144400340c38a1a001a060c50b000d02ee28480068173141c00340b189ae000a057c4d1000502b626780028157001c26680048153001c2658004814f001c2648004814b001c26380048147001c26280048143001c2618004813f000c2608000813b000c25f80008137000c25e80008133000c25d8000812f000c25c8000812b000c25b8000812712ac0044091893e0022047c4850011022e241800881130e34004408787160022040c27b000901f613c800480ef09dc002407584ea0012039c273000901c6138800480df09bc002406d84da0012034c26b0009019e120800080cb05ec002406382f20012030c1770009017e0ba800480bb04ec00040598272000202bc0a70009014e051800480a30284002404d813e0012025c09d0009011e04c8004808b025c0024043812a001201cc077000100be03a8000805701cc000402980e20002013c06d0001009603480048047019c002402180be001200fc05d000900760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000801300050036000800d0005) (ReplayFast.packedGroup 6 0x84411084211b11088621b8d96842310bc6d241fd83fa08442108d86842310dc6ca41fd885e368a0c8c19103fa113c6a941fd887a35820f8c23903e2113c6a841f1887a357a0e1c2370386113c6a741c3887a35720dfc233037e113c6a641bf887a356a0dec1bd044605f462f8210837b108c6454193832608840fe81f118b9064e2118c8882e7070c2088173037e064c0de843e880318d453d43fb89ce00fc539439987322a0c4838a8086cf392c1b38e4883171c14384870b0e0e0fec3d6813709f620241fc8400828f04f40c5815f028d137600087d10f661e3a26dc13b0a5e14a20a9c15314c513664738a74801300245334305860a29d20cbc58d0d4a065a26bca730b6e2c1c137445d94f61b4c58486d088b32a1422e8af108b1034e0698a7488ab1154542445f88be2a121e1c3c31505135637f8a7c89a71bec53e44d18d9e29ea267c6cd14f5133637e8a7c89971be453e4313862629fa264c0010f1d131e0a289e6898b24e454044c392ae2a0a260c95f150512fe00287ce897b255454144bb92ba2a0a253c153094d037e06f8a72897316d453944b78b6e29ca25ac86714fd09260008248896704f40a34315862a29fa18bc31714fd0c6e18d8a7e86330c6453f4079827601e206cc0d914e5036e06d8a7281bb037453940e181c229ca016c139005907360e68a7884fb001413e44b1878a2a0a1e5c3cb15050f261e48a82885b051421641c9839229e20dac1b514ed06be0d78a7680d7000c03541ab835629da0d8c1b114ed06ce0d98a768413082453e420b841629f2103c20714f908361068a7c895f24ec54044ad927a2a02255c67b14ed12a649f8a80894b054c53144a394022a12250c00914cd127e4fc8a84893b1b2c53d4499926a2a0224bca031509124e4ff8a84891f27ec542445788ae2a12245c5e514e9122609d8528890f17a453a44858bbe29d2241c5e714e911fe2f08a7483e7178c53a41c5801212ba0bec1f3038a30f461f80af08fe071461e80af186630d461f85f5183e308c606817d17e2160c5f9447f94e630746118c0d02fa2fc405b8bf2838b071460e43899c4a0e2471341ad835a29da23eca7902b207540e8443f887e2e6a0e2c1c5184d0ece1d98ee688f70ecc772417382e62f1a208c41117ad11be01d8025054d11b676089cf1d8511ae6e982dd1ba911a6686870d1a1d119e71288931c4d01ce1528073054d116e0028134889f35240ca8d468897346c68e8d0d1a1e340456c8cf888931bdc53e444386962af41aa444182ca0f2a1e3c4ff14e9073e0e78a7886b314d429b853114fe29cc1b080da84f3223c4458a9083db09e454240e394e6038c55280de838f0d641ba8354838310540c183f68353198c335812c832b1dbc53a418f8aae177a0c4c327112629fa0bac66d0cde04b20b6c3c7150505ae53d86d316361b3a0b4ca8307960f0c03887bb0351055631586ca801705ac220815502d205ec632816d038e070400581750312063c6228c47032a07b45f98bf1186a30cc5e18bc5017a165453941ed97962f7c0f68bf3186a2f542e08a7483db2fb45ed8beb1802305460e8c2a838307045fd81ed015e30420e3c1ed015e071c60a8c2d0016311a220c423191d05ae6518ca1088232440b58c92888305ec6308213044a07d62118c8c82f707d422081c5185a05ec0e38c168883310c0e28c27183907160bd8c13182206540bec17117ed05ee0b881c117f905c60e28441088605ec0be843f02e1110e0b98bc8888310445ec443f94ea2e5c27f8b98887b35540038d56886f363c0028d90885f36741478d9e885729d472a88ed1cad10a62148a811d6e270475c442994ee3adc2038eb887672a0477183b31dc1109678181531e09079678580091e19071e0e08c0103ca10440c48bdc8383071c2128173038110962088bda82e72f0c53d8bc502e602145394423990619c2210cd810f76360a102c20514f9107e31986ca8827056c0ea81ce88232f4c19b8bd4881f04dc09f813488130f544f4845e8803207454843fb900a203c27d83f9026e205454843f990260fd21bfc6d114f509ee539836706be0dfc13d43f5903204da1f7c36507d5043e540810f021224e21f5c7d50fb60d321f3ce9b07a63a721f2c6c914f50f8e17582e102690f8601d82eb054d0f7e6868d0f0e4229ea107c20f14f90f561d98a80879f116c54243cd950a28a448989f8876f242c486812c8767287453d43b194ea178c06a83a98bde04da1d3c7530ea21d5c5398a77007a03721d2c03d14ed048e3e987d90259040608b810102462a421c8c3a3074204aa06aca750bc603542ef438f90ca29fa1c6c93715010e2e74d896b1d39087e686821f1a1d0e26451889d026d0e1e56581cc8703245c48a812c86ff14ec53f437d997e33521bdcb030bd10dde3da8887161622021aec86d14fd0d064438b0d1109040e3d8810311090cf653c81d1159a072a073c95916622572069c0d301ce179219ccecb028a3b32180c7b914520c02150c8e105410cde2ac8a74866737dc70643319cc2050c731430d9dda0c32197c39308a90c76577845c86231c0453e4267884e099a187c5810e8905360a68ef6861b053477a430b92ca258c548430992b62a0a183ca7907760ee40e643058b2e16842f243038ae614a2180c2f110f90bf644f8a90829b3bc40a68ef285f7)) (q (ReplayFast.packedGroup 6 0x18fe20683f68c6f29ec383863106fd18d653c8165101a203c1e3841b030d18be130824886e30dc44678a7e805b00d4016462d8f6604b2314c5570e05189e23c846080f7023403d4009944e0022312ca2d0c47155c43e462185d60a8a0f3ccb903ce32ea30fcd0d0e1e343a0c9cca7085105c670c8e2c815f05c405781928c3b020c0c6461b9b66371a30cccb90d1a32ea30bce9b12f23a720eeccb903ba32ea30aca8302da2b7c1e546139cfe3a42308c1f50449183e6718cea8c1b34343888d0e81eb133407a844880132744004460b883629e2304c809165e202a302c88701ca21f22ffcd0d0e36343a2fbc7050bed16c653e87070b6117f661a8c33025204bc09a40fb81f60dfa2fcc417038917de3858a908bd73874718407b80f601e22f4cd71034e35ca2f3c04f006117961b0834c8bc73a4c75145e18f72273440745df831204d22eecec108363b0a2edc5430856053427f81f5061a08922ebc0c301a211fa2eac709026d17461a88ae70699173e29a848885cf29d42ab8883020e0b9c24545cd8e1213322e5c7090a9e13322e4c5310911171653a85ed0a9a122a2e0c553091103a624e80e906fd164e40f881b152109ee2c98a7c84b309641b285ed04f5094e05980b50255069e0d3825314fd16f646088c906150fd61fa871b0e3e16f21fac7170e3e1c8438d83f5152116f640e81368b77014c02680e08b7327244d989ae89bb1e5426e45b787fe00f415245b584122b2c10545b3816602d42af45b18c7613522d6c9d1094116ae0ea840e8b4f29cc01b812f01b9169653b80730b4706340d7459f826604c4547459d8f221e94264459b8ece1db4185459981aa07cc068857481cf039c54145978cca1984096439f92462a141cf8919150503b60bf84b281af035c076848a821b12b4086838c8b2b240c482812c8b27152c384859186222c74266456d920615b22bac96712d204da26dc54509b515ce0c18a770cd10e661cc839315022834247457182de29ca2b7c1950e890e1e53c8387039500ce14580b5006515b63c984dc876708b41188a8e837729fc12989c303760ecc4e2456b849e0922018c031016a060401645698eae1d4c53980b30489159e22a856583d607a409545638ece1d343a2456184561d122afc39d073604aa0d5c1ab15a206b20c6c1d503b204d2019c033031a00b22aec58509110a6614c829b0255156e48789110259156648785498f621322283ca730252020c06f45059cfa3a3a119ce711c9a08ca27ace291c7513ce7008e1a89df380470a44ed9bb237ba275c1bf1b8513a66d78dc2887b36bc6e4442f887a10ba273cd131a4d138e6898d2c89c3085c67e44df99ce33f224dcce71a0507ee0fd8cd483df07bc658444f992e32c221bc1ef195510a664b8caa884f108427a8e2a884310842798e16884310842778e02884308bc2768df0845f07f42278dda83fb06fc21b8dc4837f10840df81fd045e35e2210c4211b6106fe21281bf09d634fa212c42309d234a2211c23f09ce345211fc21709c633fa10bc21709c233a210bc1fb09be335a0fdc179084633020bcc1ef042e32b2007c13b001e08fc0bc41ef83f607bc64c438391d20e0a207c2eb102e2084170840e8607210c298813b0d5a154c18143b391de1e8211aca5f0a09016e11a805a85df109c1774151893605420b8c1710a0d064e0b88c23032610a461d41fb82e207ec2128c2486730ce41d944f989f20eca280c3390a01150e27c85008a833a64754453d9d2e3aa229bce991d4d14ce74b8ea68a5f39dc744452b9cee3a1a294ce450471149e7118e368a4b388471b45239c4638d2290ce211c69147e6fb8e0e8a3b373c6f2451b9ba2379228ccdcf1bcd145e6e88de68a2b088c6dd41919a660642289cd35032114466858d1e8a1f342468f450d9a163482285ccdd19e5002e0058ccc8a13002c6654507984607ea0b8c50702e22fe2283cbf5181d079677d81e4844b3be40f242139df63bfa0facef91dfd05ee0bd8cb4837b05ec659400b82f6002c65b417d837a326a0bdc50703ea0894109817d02f6318a283c1bd193d140e0de8c9c83cb3bf40f2414d9dde05321d9cedf0765140676e83b288f73b6c23d44ff9db211ea19cceb5067113e67598338887f3ac421f442b9d5e10fa208cead082108e67298238846f394411b43319c9e0cc42158e5a86630cc473344f59c2613ce6ff84ef9bda13b66eb844f9b8210de2108dac844735fc11142219afa0882108cd7b042110be6bb81fc884308bc21784371aea10846c24437886e364a217c42f1b4106466a2819083e3350c0f841c39a82070a21ecd3d037d08be275822f087a34ec2278d4a887b10f46ac44eb9a4a13a668884e799f6138e67284e199a6137e65e84239952085e0f78c9483f730e40c941ef8852108c10b81fb18b630dc0f744238846321a214cc21084b2fd46054173971205ca11dcb8702e5079611d81e5084a3c220f2c1e51e2108ee11d8429084a3c1a214c1e51e1d0ce619c8ec908523afa19cc3391da510fe21f8ec708523af221fc3391da110462088ec508523aea208c3391d9d08e611c842b1cbd08e61988e6a846f08dc2158e5c846f0cc47344233846610ac72c423386623992111c223046610846c64233886e366a111c42f1b51088611082230842362a111c4371b3108862178da68423) (q (ReplayFast.packedGroup 6 0xaca0aeca8302ba1ada39fca8308320aca39ec407150226e453b473b9a7208ac69b417b82f6329c657460b8c162734541460185e6179224cc499167e0e322fdc5fb0c0204da354c57714e909763d884fd025901be2ab864480d301a4037831880eb020403a8318848729cc09582530485092612e8248865f1a6c35386a914fa2a1423c82f3092a0cba159ca8308f20aca39cc6a914f51cde2c2858902591cd60ed81d7151d1cce43e8b3b10fd1cc647488dd06a91cb64d78b1e8e5338247518e1d1d2638c438786d08d03324c2278a77198633140ee8ca50851166e140859a8b57119c71642fd912e0bf21aec79706b9166e1af83548a233a7c21f450d8a2214346868d0f1a0a33e456c8cf68b3303440618482880318cc53b84010c6216ac0d8452f94ea166c2cc452b95020c2c5488a11098908e611c852e842308e429541c3838608420dec1bd198d05ee0bd8cc88a5f1a0429747278d023a12111c3311c5238fa110c2210bd2088c6de4725844236e2341c2211b6d0cc61988682846f390c11b4481946e120453e422b8e4a29ec3b1822b14e51c9653b875f14f5160e05185828ddf1ea437745cf8136173a2f8c09f123e048c0d384c8834b069454140378ea600da2aec5770ece17c40f944dd920613722acc8410ab1110635285350ab9003e541847908810036006800e84ff0e6c13f4587907a161a2edc81707c620842ed43d99d363a741f383d88a8f1a7c2968547091100264728008878b2a0c036807d07891c8e35285450a5a15722b6c8310ad9113e281844e8c9f193c53e471b8fbe1f7409644979452125a249ca0f09251c4651684928e1f390411b4583950215d431884c4816f02dc2c18a7286cf0d9c29547018dd61bc454746f78dee119c53f46ff918a29fa37ece2d0df71a0c71e83308df325bc74e45b58b6a29f237bce25065a389a330c01b003217f4539866314e919465408e791cfe3a542a08543029a194418684ff0cc210aa37ac76914e91bce1668dbe8de3374c1748dd48ddf16543c884c88dd737541728dd28dcf374c5758dd489eb13d411946e38fba05d236fca7511c6121214fc7b9053d1b7653b81b5155206ca0d2c9cd034915f62be85310d3e0be206fc0df14e5173e13185ce8db701dc09a462f94fa33dc23484139a02345a10fc41314f1085610f8215151d187e1e1807107950b9e53e864501ea0b9a2aac839107a04b217cc83d0aaa122213fc2f9049e09fc317444b9a3a112c67b8d008c1b187c306813687b30f6454746d99a1a19d468742a985522b74153436d86da2a3a237c07308de04d236bce311d461b4e7208e93046e1b463408e828c2b2b7418b416382c6185229dc53b026d1b3e1ed896b1505163e2c7858d02591b36540840109311b2646e887c8d8f1acc5168a048297052c26246c594fe0c6c55983148d73050c54844498ed211222b8c6b9150102160428570835b29dc1ff81ac8d7b192c00181348d771a9c5078a048d73131458c84a8835b00f40d646b780be05b235ac7b509911ac65068a048d5f0dbc2db46ab834e1e4c18946a18b1629d234ec9011452281234ac9010d2903763a2819503a100de53987510eae29dc01b80dc8d331d443ab81ae8d2f1004540469594520bc450246939b7e377c6d584e88d2300f420182a48b0f161c2e0404b81b6012c06e43a98bda0ea2346ca0d15011a2e12882ac8d1302bc60e4247848e17922eeca7902b607540e645db828204da1aeca7f06ba12d211dca8104763a542a086610bb505f62368ca714f229dc64981dd02fa32bc66145298476176a27cc23b09f10d9e1b38528846717741b38232882308ec208433186ce0cc2281c46d0a0510be2f4842e837f11b42f48173037e3722108c5e90421108e2368173084634b2110c5e9044114562f48514837b11b40de468788da05f20f7c17308da07ba0bdc46d02f507f623685e902e607f2275c17308da17a427544e188da05cc270423f88da05cc11f442182e617a42368420845f05cc23685e9045e37ba21bc17308da10da212c46d02e61092342c17308da108c69341fb88da05cc0fd417988da05cc0bc40af88da05cc057421788da05cc10b8d028a17002c28545438476150a19cc23b0671140611d8500887f08ec21f442b847610aa297c5dd0a5d14ae2ee852a846f0d9c11b423986ce391c11c46838bba39ca340c5dd1ce915fe2bd857f025919fe0b184b28cfb0594106467b889633846754679936626dc54846758e3e1c6c09b4673950604dc2ba87ad0611037e0708aa301bd19c66e9840f1ba902160428a7a8cd30a1c146812a8ccb2a143598a2d093d198e61a85f5186519867518ea507163a34748465f9d36192c74e465d82e611b465381fa8cb70b5c16c8a8e8cb3237445e4657829a13fc18686508c9f132c591844885270d542e8829304a514264b583dd1505002e23685090cae329432a864f0015195e0de800a8cab077464845dd9cda0e7c737446d98ae2a042008c58847711b454185dd14f105ce32a817307f608ea32aca77047601040b9465386e229ca328cf0103c9193e0be817a8c9b161c2a884888c9725e44bb81368837106c20689ae8c93238c53a45cb8b9629f2323c9091409191624580bb090905be0b7853f0631173653e854b0b99190e2f885f315210d76583835c8c8329d409b84fb0761) (ReplayFast.packedGroup 6 0x83e342842e8417082c10781670ebd220e10280470419220634b86dc88db11b43f848779a2e12ca434c2f310c91af643486bc90db384470c47f184e215d44368136884738443f841a385e6068a0e1c42303851f262ba84c08f5323742f047878f721ea21d8ca7507521e1c1d843df9a1a343c1ef87c890eb1c3c3f3ce8b15062a0473c838b0fcd178e29985e286fb0df424d487399c21a122cdc2f30b351cee46285790e7521c647f8a8090df288c33c486d8f5e1e5c25f417182e208da0d9c1b3154606c20bec17d0f6d1a0634087b68f7f377c3df486b8aee1da441e486990b2345a048c091011e2a3a433ca79194e07740fe486586be0d4a431c12b0c2319a4016430d86721bec0a68e7f061a1842411cc351866208c2fe48618d2e12b242fc7670e89217613d85b1026d21662348cf88f8700142fd43f59a1a0fd468742199a1a343c10c87c28ce702ac05280a90ce508766868d0f0db2087410c845a90af3434687821d043208f2014c02901b513c60eb84f090ab1c9c74941b9878e06e2429c5f711b6062a428cdd31baa1d04236481d992629dc53c8ca703ba2072349c7bf0dce1a4a427cdc71049213661a81331865212e37e8232908b34bc3bc47499d361d2474e483d8d361d4c3a248378e4e194236dc03d0fb5009601286da906b330c3db468b85aa1a2a418c5350c9920966ee87be904705042fd4199833215d240ec42906f90db632d836c8d3f381470c436d86da1fa2326c69f0c9920666f085210f560d9c70487f18a6638743f8480b86fa33b2404c18d03a111ee1be84de861b3a441868e9f082211ea3ffc41109db11ec18644e789ce10bc274872909d91ff66da8dc68ff737743df8e048ff315d418447f18dae14a23f7cd2b03851fb66038a7314ea307433184e08fd30ab455482aa884b109421747e78a661b442f1c5e30a51192e74d864b1d3913c611381ae846b08d427847e5825a11062a984408d77244c51486ba8fc713a427647db86ca0a923d4c1230f51107e53d8a1b083d1f3e21784e70e1b34343868d0e8f9b29d4473855709151f2e6e985931ba9139627285ef09ad1eb63d68817100d1f2638b8a908f8f288c548479f963a1e7a0aac53f14360552399c733150515260918793121615223e2c7930a911f0e38681348f8323ac2504659904e19623cfc0a50152039a3cac0a50c8114467518e910a22195a1c7c793071d1e1e58584868e771c6c47088bc81cf2a0c2ba84c101ce1eb431d81368e6728cc0d245e9827e04da29dc4eb09d913fe4058b03101d11b640b8136884f1ee447382f78aae28cc399423b89fe0c32119c79f0e4e14ec11d41f185ee1e543c381f082e70bdc3c387950e7608cc2f4817308da109c71d419185ee1e7c0c846518f3e194232ec7950f0e1972294c79f0a5113b617b84ec837f1e543c3873b037d108e3c387950845147e17b851e86670bdc19941ef8f0e07ba275c7870f2a13aa270c7870f2a138211fc7870f2a08fa210c2f70f2a1e1c39d8420886f1e1c21b44258f0e1e5421246858f0e1e5434241fb8f0e1e540fd40af8f0e02ba1bec79506f9085e3ca8787042d142e3ca850a80171e540058cdd19e905363cf814c861b1e7c18647bf85ee37ca3dec79519b51ede3ca8cd88f570bdc6fa46598faa19621bdc37b09151ea647384fd10091e965418a3311fe1ee426047a3950a117c56b84568bab1c1c2ea4659918a160432c45b794ea15dc47385c50c8108be1b285b683fb1e5417b878703fa13b43d0822e8caf1e7c28086568c971d2409f864a8d9b001c54744e38d2e13145a086cc8967138c0e141b595c20a8a040c08100c7019409a405f80c6017c0da415782ae052425947a18dce36fa3cfc79f15063ba451a8eea8f3f3ba42408eea85ef37a417b8de9105e37aa17bca7f05ee37aa225cd0708951e762bb8a7481f703f407d470d8e1a087453e449d830a29e207cc49d01f213423cacccf0e72334233dca7d19f2341433d43319d2238b41984407880e1e5216dc03b05b60aa23cdc6d11d251e663e887d702591e56540896709510fee273842e80830fec0208a768f1f343410c8d0e8f1b29cc041836f01bd1e2e3ea87848f1304b42aa84c882f31e1c53a8c1d0cc605e2344c6890f0f2fc405b8bf28d7b33b468086bc8f0b238c40847838d06372a3c0c6a30d4a04b23bfc557111112ee1848b3309751df66e983e31ba91dee0e18d171a551ca66e985db1ba90186030813486631bec73f40518626014418d41f18e760cc423685e902e6109c71f41c38e76070a0c8c73b0a1a341c0c88d1b0a2a34bc28e81f106661a0c2908dcb06ce37842998df50e5214a2217c73b085d1de639d81f08a271cec28947778e7606420fec73b03f913ae39d84ea845f1cec11747758c620ea23b9c2dd054d1ab604284890d5a29ea3b8c36f14fd1dbe4e689ae8c930f1c027864910111d8e179835f07d51d7e13b81a48c3b0c6c18b82510c391d6e23184650e69129e23284a68eb308040ff81868eaf00ac01c82048e9720ec24f460f9a36112c234860e8e931b3c284813487e30f3c1f882c28e8f19d453d468f99721a3c65d47438bfe29ea3a0cdd31042375235ecd1919c2137a29dce791cfd130e284853a897b2a0c25e8b3f0985095e12b8a7e8a771b3c35e42578a76095a1aeca7f111a0d7235bc60b139a)))) (q (q (ReplayFast.packedGroup 6 0x28a424b8b27093d222641288a5102e374a17ec54f05fa222247bc6fb115322a471747c58fa61f1222bca8508ae0f3a45dca770b2d22e635387530add21c61e385dc8a5b010413743cd950a0bc41e644898a5a1514244463f830618fa240c481146a2a0a053c0a9014e22d453a40e581de039423f485981e215d20dec1bd197205ec3438c9319222b5465d41b7808206da306c6a30c1920b648581748e7723dc53c425b90b229ea0e1c1fb0385082e12d820a8d7b209c39d41fb83f61af236ac0ab0da91bbe41d86ee8deb02dc37a4787812a1e1a35dc91714f1063e0c78a7483830a0c0e0467f87fe21c21b9c3731175179e41586ba89470e740f4867e863b2a1418e8454891f2a142518b3d091d135653e88b909a911fe23f8a74852f0a5c2f34441905a11022efc5df1c49125e24b8a8484ab19bc53d81750f0214c412a4017802e004c0f04019803a00640f046a1807a06aa2e4c1950ed20812204c8490b91035e350856e81a7035c069890e835706ac53b427784ee10224a4c94914fd257e39c827713e21152311ca330c4525760a0838880c3073c01080608a232a0473c851092b70134021820692b3239c53a4957834e0c4a4aac42109e9177e71386f70bbd144673f8510929b29d41d481370a9a120a4a5c6a7141a128a288ca831d160e2c2884949849e0c4a4a3ca7f06c201fc1894787939a1e1a4a2c3ff055124f649e8a8291ef0e1c0e7804911ed00860e78021030d250e47781c995a20722332c665150925064dc803d14ed0096028802506351ace542883b0ccb1acc5a18664927f2a0c2af893d84be1cfa49dca7d0bee1a6c2c849399c3e149c1b385330a86053411d842b11433a8c74986d10e1e135e4368e32896f0f5450687a286d3135c13784b7010a0da41894899913222845484163950611e40b1424b88ce37f2124c24b04910d0646e8340858f237416346b18d4e1ac249bc583026d24d603f80de9253187c09a4927941a20ec34e464f839a059c1c38a7d0ed2193a07dca790306105448b40e981d203ec09b48fb91f62a12492ca7301060dac093c12701b1185653f8615062923b62818a79194e32bc47645a599d619ec683860e869723743ea87b9100900be47488e106a100ae015802f0695012e53b8a73007a012c2d2492389e22a3a35ec6890a0632bc41a8ced042e1af453d44f189e229da490cea30caf10ac32b491f8d4a122248eca79039e187c0c6491b9d16252c746491994ea15d40cc84fb03e5216611f88588ca733e410741b3836629da1b4c3690ca5079e333818514ed078665c8cbb14f2079c0f0491783b201241c349118f72239c402490f94f62834267490791d2171247ec7bb078523ee23c82c291df065447748f98666148247bc1590269074e0c681d291eb094c1a6479f92061e7a301cc350c0630ca479c76704f11c460b384ba88ff120c589847e8d672a14359871083c3078409a4493950a1a9c24941df83be2a3a478c25306a5091e12982468fcb098c3f248ef82ce061a476c19309a7195441a44cb8996134c5948a7c8df31be474d4275892a019c1d1827490e70844439419992c625940cc48eb878e121246fca7d08f20594102467d94fa11e433e441399d6104c3f741c187fe07020c9c44f03261eda0c7c769031d22de02780328e832424363427584a609d2365cce119d622dc53d460d943618ac29f87530d9514666df851d0a32374c6ea87411b96205c341860d11af345c3bc48718e7a21c44d748ad90d63022184c4c1163a0c2231eca7d146618f211ac683115906e611a81b88dab028c31886d491ab15dc41e45918b2229f2188cdb50621234e6f0851e91a30fec2348a7a8a9700142ea43119b8e1fea0f2c54b062105360a681e4919f1ce43538454861b10ac18648cb8aa2121242cc4b310b2070a0b8c2111c0a05c43f348c79c5a08da461c7251b9522fe7178236917708a425341118222121245ccb0d062121d61b38874916f126c35e479f8f261ad2117c28b045d1b5634d85d50da9089670c82111c5a22da0fac1f5044919ce541879f0ce522de11b87e68c5f18bc3f748b5986a17ec61943bd877a0ee422a445795ea115a0aaca7b0d461d4c0aa48b1806209d23e2c90b0f8922be0578428915b372c455cde10f7922a670884ee8a0b3a047488ea508560ce40fa85050449229e61a859f1865229641287bf0e8213a436c83fa913f3a047488ea508560ce40a681e50a0b13b42088ea11cf2141244dce1f1c6116b651885ac9123224444245498cda15240ba48978cea0f921adc35b06a602243f4433186623a7a3d5ce9b09863a72377ca2d0c8d187639386508a2729fc1b7861c813b026404e86ee8443144c11047778eee088228ac5130a29084e3bb8514829b053410941f5829a07d228fc7ab0a3d224e3d58e0a8f7b1eac70441bd837a1ef20bdc17b0f791de669887788f6f33143db44e589ca29ca3e2c8290f891d7e23c875e8b07029c2c145cf812a173a2f8c09d0be120c6419883089c7138c54044bb89762a0a2aec55d14e901561e38054829f1a5c0a7408180ae0202439c6d10ca12186430867e885f21cc217463d8c7a11223e1cc3518661f0c2fe488f85e60d842e846f58dea1d12224ca7d0aae112231cca8312d218e425d488d83d207ac334488b8ed21912443c03b0c411a160c0817f0255) (q (ReplayFast.packedGroup 6 0x340446b40399506059400783ca805300e401440af815e1edc65388ae8907142c24148938cba250c286845b13a506c632e89430a1a19ec4e9414f802a053c0d841ef939e07ba3decde30f791efe6f188928a3f378c28f47259bc2224a275c4eb0f7d145e3928516933f1c946e646838d06145a4c1c6831b991de668c87788fdf34643f741bd837a33ba4a5c1bd19e1002e0de800a82f705ec677494382f633c232ec17b0015137e32e84de8d131974676444f8d12113a281c6890a0502be057844e8f231e44096483f850209341a9407180e229f2010c02114f107ee0fd899e8023004441f41ed83da2a1248ac7991305096e0fd825a905324544a14309861229d206dc75301b51e1e4a58a8486f70dec53a41f3878e06540f94097812e1e1a3cfc8290f3d1d1e051874691db23842aa88bc8eef36ac423460f831a0e1a287cd23194e06f453e8cf70a1e1a243bb88ed0c1d263e65381bd02fa26d46918777108a263c4e444838a1a120a4e9c8450eed120e24187768c1f183c4224847908e329c0de49cf815e140a4e4ccf119da112a423cd231392084a347c3930c7d116e53e8cf708d2211a00bc70d002e1a3c22d49c9801614346708cee936b002c678850c8c1f33c4682860e8ca71da446a450f99ee29f4005850f0a1a11a46718cee803320942748671003210ba11fc23f0ca5265e6df8dc70d25250e3e986b491a329e40ca81671285163e14088688b1b16342c7871b0d69194e4688652932719b4096496385e21ac22d5c4f30b551a8647487708cef08ac34b86770d41222e53a873711151ade35b8a7886ef20a41bb4935834e08ba490c55711c221f2107c3fb041e1d0c4c948a99bfa13cc454483f94e6094c49a4771936a201213dca7d0d361da413d434f9d363a744bb86cf069e29dc0ee8a788d271a4c41246ff8faa20fc17986ff117913a641287bf0f4213a229ac0850a6a1dc44a442619506098439f4665950a210c33242339d1a38742938e3306ce1c3c11986d10df6178c716861707111dfe519877e898f258c26348db941a115a192c325063e1cd2452c28b092a0fda350c6a114ed20ae2408a2906391d1e055874689272a144158492839307240c3476f8da22482288ce8b0a66144202bc7d50edd013602b804d063117ce01e83ff06ca0a2c03944838b4a2112184c5f311b6120a04cc3091505025604c809502e907b62b281ec8b5b17dc45285ac82b3056453c495d8f6a1e2240ec95d0bbd01c653c8a83001e0acc03880208d97265c71246c98f721b2228dc9010d61145e28b851b0f42372a340cc1d015e1a0440e86ca938b33842d244298d1210a24d8c16513611b563a9853f14361b524e1c7390e8927062468491151d0dae53f808306420dac18c48198d0614746e58333103118f631e8554882733e46708d23082526fe6578834919729d439b88cb025926f633489bb86ca23d24b5cd23108912be2578a808d971b2c69187ee914b1dac2fb47a780fe01e2126c2bb054d012e53b804b02fe0604126449989322a0238cc7690e891c4e1db896c8cfb10f433e40fd950218c407e87190e2619e425647918f4e1e443c448479a0a346a3caca251462040233ec847114917a61c881c0869f1a3c1a745c9814217222dfc53f0b7d1726051879487770ee41dd457184a209f2184c5750611138e4e687d5135d12a6418866d0e3506d653a81f309060cdc2e4415982b207542f440ef94ea153424580ef10fd01860d382aa808f250439e81b4804329f40b280210cfa237c0238060893f127c4b58a04892f125c54241ab89c615c4254873d03551b367128e2706461b3444c49b1936229e24dac0c3101d041e2ab88e1020d03d653e87690aae03d24d8c419030d06d60da89a4935b1d1c1f246298ed218a24d5ca8508f20c724d4ca7b0d4e0dfa4d3c71b0e971e040e1441d88ee10740e242d585aa1d2a4d2c73d12820a924d0c3c70c16061a257c4a9163612ba4cfcce104b50816102820d008e06324cdc1d50049266612887e88f8328bc3b689cb0f81123e2478a84932f226471349938f1e1f0a22dc78f08b61b620f1c1e3151d170642185c0896704a404180d883c33a2c49c41c38a62161a0c9c65d19c2137c34481930d9629ec25981c30e1a1b6400281e09093069c25445678472187206ac4811452159c54240d181aa07cc0688136874b069c54085751202131206dca7304561d441d280da908f1e8441245979092211c2cb49919b8e222641288891ba9126e670849b131f1a2440e46198e1a18624c6c34900952486749853712411d2e12882aa8a233a4c28843cb950a0f2c240874a930b29d4473818e91c729d42c588e301a9186623486d914fa000c3c781348bd329e40e78aaf03a1081e53a855711c21da42c5848a808b01140298206869f18642f481e085ef0d3c47482f686130c245414983825a1ec43c449818e721a9c0f6448f9212123a0adc3890006177a030c06102b604d22adc55b15091b1e17886c692ff1204516831c8ab7156c247ca0d091d09b61ff826d0c7d25ee1ff803d00e525e624e860b0d7525c61798495096d25b65408633137204324b5c3d51416189c1798a7e84130cdc2ab8208922f199c0e08a7690eb39e470f852709ae21d2450ce050a53387c29383670a662284294490f808a16d214fc281053d0eee1dd8186892f) (ReplayFast.packedGroup 6 0x5de3d08dc682a3133447784ca829f113c3db8ca708510246145801105022a04333828f19c205f4675849b14f229dc0ee8c93194e2234334828d04e60a1c12980791a460d1471c8a7514f601ec09d8dbf183a38444578055012219a4540813b0f8a05d2048c0911dae10d44a381a70ab205d2048cd23194e06f4333817d0b4a211446187770a2e29dc0ee8c931d5637f41998dab115e348c6d98dc70f7a01d470288250d262224394847b014e33e4456823e80eb39e470e852706ce2a047468074811f3384140828b0022329c0de8669051a09cc03c8d23068a38e453c87771d1a3aac6df8431088e2a0473c8ed70cce29dc649817d03ba169467588450936307470888af00aa145c461808f0cd204ec54087c502e9023e6fe894706660a746d58dd31b6622ac6e38e1d104a149c702836700eb386426b89390e1e3a6c74e86170c3a14244ed4069839229e202acce100aa29ea02dc52106ce3a344558e1d046638c470c870f1c0a1b4441285e31b8e0d3c6d9847b10ed01563bd87ef08d233e423d40118cce29dc01e8079150611e4334888d050e094c146827300f604ec140828f06ca19bc3368175093a29e4008817700d21e9c03f833714ea239c3d882f1058a17c4264885b06260c6421c808f08ca0c9c191818d00aa106c20b840b0e7a248a02aca8314f2059453b8169039e073413282690766054402d8403029e0152034ca810cd229fc09d87c502e900463338c930516329c334813b02ea0a341398079150611e44468a81183a22bc53a8455073e39e41e78ed719c21a1c0bd817d0b4a29dc53c8d23108a33ac24d8165093a19b43378a7b0eee00f4746828704a601ec7558281051e0d9470888e70f8a1ec453f8dfd0f4e01fc232846300220e7c53c81dd093a2a0c6df873d12fa1dc440788051b560f1c3418783066601a453c81ff0eb203c423e8417076a0eac0c683e304f901a667c847b0fde36cc6e387bd11123874702852709ae38641088233012238e47168915103a069c3104011935e106c0088a7f150629e40b283c713420e1c118818d078a01d4034827c802305ac0c6801103fe073a008c33708fe29d453c8d2303ba36fc67c847b0fde145c461833300420654116823103ee121417d8d0d0b1600441fd8e39025e36d44cb87491c0a1c04392852882d701d403484b0820729e40c3838704620c940c640919d1a08dc368861d0bc61bec74e8e39125a245203cca7905020a2c4e6828f150201e46d588471a4623fc396817d19261a1c4a18669027605d44d7873d14ee127467085a5108a1a0c675849b128213c43d98ca70cda19bc1a28e39091a1244446828704a60a34139807b06ca38443e28a7f1bfa1e9c03f8333066e29d460e84ff12221f0447388af078e0c040488ed705020a2c4e6828f150236ac6df88ff0e5a05f4649868712861694422878314ee12740ee89af136e16e41c58e791d56223414e82511ba6063445583871c3a149c1b380f119f211ec3f78db31b8e20947028e191272135c745870f08f20ee420586d108b2194423186fb0d9a38b2048c94705460c6417282e9012103c60ff820103a101e6540828b051e0a044e688ff051a0a1c44682530cce29dc4d789b7136636ac33f8d2319261a1c0ee803d1cf219a4139807b02763aac6df836514f633840bd877702d633e403c8a810cd201fc53f813b0f8a05d203cc0db00f2384453a8c1d066e1ee448880970f82239c27f80af0186329c2d28ceb115e2114680847b0d061e0c3f78db31b8e147c44487bf1c3a149c08182031a1a1a840788e11150223fc73c86310c560e240968e310f8a08446fe869f0bad03c622e87b91c2233842858a7b136e23fc1c5892b12ca25a44b3892d0aea0e2407480f10e2a1a9c351878110fe1f2c76b87890f8a246c71c819088bb2a0438b845d01e21c5438e82c50b260f3c15183d50dc9117626285db0e41040e7088e1d0a4e1ee453d89cd150223fc4d78e791d5611746fe8e0509ae386410885d7020612044ee887f125619dc2ba41039d562a0447f89cd135e29ec7088e1d09ae386473c85270422175c3dc838b0cda0c040818ed7125624b42ba83e50f1203ac71c887f123614a2081c301025a0f3c1ea83e5098a069c08182a301d6176a390c1a705451c5e1ea8a0d079d1b960d384c4832337f40c846a18902277442c887e8cef03ac1f245d78f722a04318862b12660e2418087891c5a3b5c71c86fb046e1c9c328445d94f61f143c0812d0c561172101c6750e2e1c844098a9082d729ec4e688ff135e26dc3338a770cfe04ec34d866f02ea12743d9816b00fe19dc53f87090dc21b942b6896106a21a842ba416b94f61a6c33688ff139a036c03c8a75066e07fc1018a3312221f044738769031613fc180887f0bae11541e3816b01d60eec073467794f6021403f816b14fe19dc50d84ce93bb120423c84c088ef11cc23b865a93b71bec0ad8e2c93b329d460e8663086d275e41a8655015d137e23d865509bd22462a6889093ab381441b44b594fe286c25a427d84a20c9413e49d3928619ea41bce791bfa22ac3f1852311520d9c70f84d70df61c3c41b49c9939e05ec73c8dfd19f202bc34484df0cf634043f78845118636cc4558dc71c3a20942938e0506ce135c70c870f0da2194437d88a91c5a1f8c1c4874307f526d636886508797))) (q (ReplayFast.packedGroup 6 0xcf4034845f19c207a444681eb03ae105c23284630ad626f43808a75180e198c27d8677139105b63368e391d5605b433b8a7482db3a2c76b8dab1b6638446fe81911c3a149c73c8367097a1f9c412870f0efa1bdc71840ff94ee199a05cccf91a0215cc3bc40ad950203542c080ff0ed21d943b5857d017219643ea88dd099202c4333866d02ea0edc2aa8915015a1ec42dc835f117a0d040d388c9118222642d6816c84af2834377417194ee199a05cc58114fe286c41388c50daa0d7405c82568243177c71640ff8b022a0406a8195078e29f40b880ff073e0abc0c287d511ba16e40908cf9055e077460e8ca7139e32bc4eb817101fe0e7c06a8a810cce324c45786591bfa1f540ca8a7d078e061423e800b129614346d589d30a2a3aac708846b100618844d78a830e7a249c69183151dae211428b8db306be0ccc0c882810d16387416d82190a4e177c7188e7904221f9c11b8e2d1c323814412843d07f6338423d412182420e7c46e87d50b0206544e687b900ae02541dd866d0ee215542b388bd024a288c46086790ece29d2090ca8302ca01a4058866d083615544db88bd118229d43b687670ba6070c12e8a9110fa048444242af8cce29da0b8c65914fd03fe653800b183a273c65789d7129614346d589d30a2a33e453e8a8101aa3aac7088195078e19646fe82af03ba061423e80ff032a03545408a7d055e0f1c0c2847d03ba19646fe87d5194e002c60e89cf195e275c4a5850d1b56274c28a8cf91d56384423588030c4239e45418667124e19fc6918c931dae2114457835f0d060a043458ce1062a0ccc16d821908f636cc2ef83fb0322148421e8e1d02e103fe6df8e790cce324c457880b1a0203fc0ca8a7d030a07742c084c911ba1f5467c8eab11fe249c4e687b9012a19b433f85e11dae1e8c2aa846508c60d7c691831519c2211428b847b07820efc0b289ab067a01a444681d703b6105c2b58a8f0aca0b9415b43c18ee219fc53e85671056223434f40ff95063a340b2833d00d202c433681d703b2105c69183150aaa177c42285171b660ccc0c885211c3a3384718847b042226447028e191c5a08dc368846f08ca118c380844f0b021f5446e8555117a230446481950ea62424358843b0b72106c17188df01fe0cdc1e0840912662452227ced70696178c277844f0e9111be2c087d511ba22f446088c914fa13243d189090d6216e4171876714e9113e3e787e2856f00d41534171904a38c40b842af8cce29da13bc66d016215542ec85d303860abc0ba40178ef6005c02a41f79b660642086c4fd0fc9035624a81f71b56384460e8ca7139e32bc4eb81950ea60f1c54086c514fe37f406a8e3905160d7c53a8b130ed229f467c89d31a46199c4ce898f056e211453b8c93016219b44d1899515061a0c457838b0d1a0ccc73c83151b66064470e852706ce06541e3847d07fe0adc54185d90b8e13ec3dc82771cf23b5c1ff81dd150636ac70881c11b7e17841f08ce10bbe11ec7188991021909de1f488ef039612c409f85390a5a11ba086c70f1c0a1b4470c86fd0a2103562c08a81078e1f5446e80d5073e0e4c1f48a8311de27340d284bb024a02c43368555117a16f43b38a7481ab1b1453f835f0516199c53b83ff11ba1f541798a81032a1d4c1e381c1114a18fc3058a8311fe1ee42f08771016219b44c58555089e159c53e827708fa0434318840f128a1fa401a824f01a91b1654080b10cda19dc53a41e39c4a389c40e832b0646078a23ac80b08e91a7e53e8a830f7223746df85811cf236ac70888bd101e23141f08dfd103a087419988770a4236cc6e381911c3a38c410887e7046e38b470c8e051a462222227ca830f7228cc22786c88c0b340434f4567950618143e440bb8176159a350cce11a021a82086c4ad021a03a2350c3330d3f11ec0db468d941a1a52296c03d0a5919de3e287e48a93098c2a4462182ca106403445f59b7e213a2ebc6d10a2106de6fe80551b6606444c884bc815b02b40db45bf88f622220c8c99f0321126e299849a8b5733e46808a7d11ae1de400b857399c211ea25ecdfd1141113e37686e9097902e605d80b9089d06de05c81b6846b1fd46ea8dbf0469159e05c826e8a532a144808786837300c42b241b7837206da268c1850679132e47f86e302ea26bc49686b487831a344d443bf877e0f04034416d8ea605b40b783d509a1132646e86fe897329cc603866303dd12c61c987f9150112863f1878f0e1a1df224dc6d70cad11d6680805488e338742918e3106ce1c3c3b7445d88ea11c4547437189e60ee4719823704221dba1a5ce331c5a088c11b8566862b348c53c8a7703ba05f4405849b00a905b618d86c5062a29cc04283710ea612e203ec9cd069501b600d801d135e1cf44a0825106de0a8c1f1807d00da203c3dc816c80a7014c487412f8bea04bc539406b83b2012403544559b66260a227c7530b7d10e654089030989100e4e58a2f0941038e04285af01c50d3605b834c803336ac67c8a7719260774217801903f60f266da843c853b0a2c1b2829c877316ac4544301950612c457a83c8853b125447a427d94ea23842c5806f8ed201ba134c667052e29da132c3d511b5080674d89751d3907fe1ff88a482ef234c0bb851e83ef15cc53c41c98aee1d3c42f41bd91521bea0c8c8ab0f7a) (q (ReplayFast.packedGroup 6 0x1c71c8e8b150239e41c585b90f8a26dc6fe833314ea307458187c1115e17142ba84c1062a288c0fb86431c3a122c293887906ce389c24d402595061ee44e682f314fa0d7c01683c70082047c39c86a70d46048c0af828b0e622a0453a8771101e171447f84fd0f8215d43c080250982277425d818310560fc438b816707d2118c2328069070e08c439a82e50fd200ec424415f9506273408f86a302462a0447f8d23135e26e4649868714ee07741c58e791d561a9c76b8a7d008236fc67c80071c7236ac7458a75183a13f40578ca70cee250c33d81b1115e37f4422880b0d061a8208fc02d0ea61d12046c75b0e6a11cc1e7404195061ee44e682f306be001c0168753078e1fd440082810b36071c3a283790576241c53a85c90e721a9c35184fd0f8204b41c0803b135e2a042ba80250982060c1dd403b94ea2a0c3dc89cd0e7a0ab40d38829150215d44db89b30982288c43d864306f5009653b8666800f001c2c0802d1079001e01d830f150a1604016866d016229f43a983c7004a2a043a286a50f022a0c24a88ff09c626dc2b687b30faa16e4248848d068a0d7c3338a77030a273433f8581099223742aa8403099622f426e84c111821fa436d82a5144601045488007011a0af432d838708c6266a046c5e105ca0ba44e0846300a20da430385da804b16040168753004a1a943a2403b8cb229fa012c659150602c4336812d0f6600041c0835f194e002c3338c930d0e05f44a1850d1b5619ec28a8a77030a1f544e6867f061e2a142c084c919f229f476b83c71bfa00941458281051a3aac2718dbf1c2223742aa89150bc21dc445e81a70212047c46483c10db206ec68084cb11ae277434183331a461dec6d981f71b8e3874293803b05d60b8417282e9011900ee73c8dd30546209401d8e0504150096541835f0faa273433f8a7d078e2a040af89cd0faa19fc1c0835f150a00940d38914804b1fa415282bd05760b5c16c838703aa075c0d08025094e118c3ad84770389082e40e84d70449057e541812d0f6600041c087d5139a23742aa85e10ee213741f087e9054a0b8417282e9006a023424082b6811b29f45428565079e118c23283b308fa057c09a808d009a082a0e2c3b303890f066708cea87772a14240895f07e20fa43ad838682331fac4018118861f00b43538753061d0d063538926856f2a0c2aa85950acd0abe05c846911ad081638b84ac8173202c05c4125824a1f1a00bcd01002d00b6016872e82bf29f4095868502be08140e842778cda0f3211ac15b09e9072e41287be82db12bc1ea89568243094c447402d805a123c540402d805a1da453a40d58fc208d2056c2870ad500b65408341078e065453e8121150603540568a8102ca05b43108dbf1b56329c60e8667192622bc4e78caf13ae0c546d98dc70016252c28689d30a2a348c42286830f0605dc034860b0922123457884791d560d7c058866d030a11f419e81d90bbe072c0168277076d00b60b687d5068a0d24016827711ba29f40ba891500021ec40d38565101e1fa444183e2839738e40e581d714fa2a0c23c81651c2237f415b81911dae0aba1a0ca7f0f8a02c433687e514e90abe70e8e311c2238742938e7904223a3438786d11d2615045418e1100ea195c7028ea3055e209215bc44d086a220c0c68251064a0c6a157c6eb07b109de0e18a7482db29dc33341219502329c0058c1d139e32bc4eb894b0a1a36ac4e9851519f229f406a8eab1c2206541e3838b0cce29dc64981dd115e202c05c8683055e348c18a8ed71b66267c0bb8341150204843e280b10cda1f9453a412181aa2a0413b8e39194e002c60e89cf195e275c4a5850d1b56274c28a866714ee077464988af101602e43418a7d062a36cc4cf8177055e3b5c691838b1d5638440ca83c71bfa064470e85271cf20d9c0c2847d02da36fc6e382b71c0a135c70c89390e1e3a2c368833d0ca20764090434194fe37ec23386590322148471c8e1d1c621c3c11c8e790da2194429b86fb0cae38b47518e191d26381474586211b7e338423d89908243048437d42b799f236ac4448ce108f505b60c2838b0c4205b4745849a84ef035454088ff0b021f5446e8057012a19b42aa88bd118229d43b6876710de09da157ca0d0d3a0976058866d05e105b623e862111fe389471386f702b6177c193818d12d225e438881d0823337542fa40ad815a1da453a40ff9dae38446fe8e0500e902b654080ad14fe1f14058866d0fca29d2056ca81016219b40e583c7032a29f406a80ff02da2a0c3108dbf1b56329c60e8667192622bc67c81dd139e32bc4eb880b015a0c546d98dc70016252c28689d30a2a02e4341878302ee348c71c8eab1c2237f40c882af078e06540b68a8301aa2a0453e80ff02ca01a433680b10c161884506890905e228140928a2114ea1d9c2ec85d30606048c12e89af09fe0b1408c8678855f3b5c03a8ce10b7e38120e5c67714e905b6653800b183a273c65789d7129614346d589d30a2a065406a8a8114fa03fc0ee8667192622bc40580b90d0602b41798e391d5638441e388ff071602c433681851a460c54346847d1b663b5c4cf817702da2734179835f032a0f1c3fa82810b36071c33f82bb059e0de43f482a711a2072c12780350ebe1d6c2b283ce82db36fc6e3816d02ca11e41dd83bf1356) (ReplayFast.packedGroup 6 0x3d4708838910a2016a08cc40d02e103ce1e38a7f1506199c53b80f30e7a09445398a77007a162c5418a7d0d361da42ab8257025200142ea826b04260c72079c7d51812140c6538caf09fa39e47468a831bfa29fc53987771b560f1c0ee883502321a6c12b81630faa162c27e83c701e619b44d782130aaa1fdc4bf8920823329f467c89d308f2059415b8d2308362114034868304620ccc14c8667183a0e1c649866d03b607642148555103a192c10e81a51b6607dc179852302e23aac2dc89af13a204647028e1f03fe3b5c1e7837119c2119423188a703f909461e3866714ee29cc0b284790e7a0dcc4d989b7007a162c27e82f304ca0944179816516821cf45398a77007a162c1b7839b073a023c2d98031134a01cc025812b034e08ac09d807b122a0634351818501b9094618e88cf08c220ec323856308c60b8c0a1825d10760bcc1328647144e00f406b81ff04a10976034841708160614491425185321a620ffc2f304ca162c14c8231007a1a9c32380d70ac628843aa85691522050c3ad8627073a16cc0e94171872607fa0b1c5570ed2199c34d8a73007a0e4c1ff831d0252152c1354161950629fc13f841914e60dbc0b08a83083229cc53f836f078e162c1b6873d1372011c4a08a7704a204a453e84790c42065414c8387031a020c02980e101b20ed42b041618b36223c14082f3137623a41ba8379016e16cc05980b502c2058c39e89b912820a9c53b82b105b205fc1b983c309e211720b1c0b11506058409e82f304ca10641e3825d08f2058c31389ab127a260415b808b08ca0bc40b88a83083223f43124171893e05c417543bb8fea200c4d7425d82c204f41e38a7d0d361da42ab871912fe1d441738a7705e205fc12e8456876b0bcc2d988ce825329dc2c58a7306de1a6c3b481e70ac206bc0c6808301b204a4103436d89fa29fc541836d0fea200c07989ae875f014c06c40f3856e120423c80f314f90db61c981c114ee199a1b4c15f1a010cbe34d86f4864310a4405431f950627343d2415194fa1a6c2a7870902a10b7e34d866d0d19041e76b842281e71a6c3b480f50892172c09b80f30aaa041a0b8ca7d02ca1a14095886102e225bc1e983b30ade050c3a6875505c50ade1cf890906390a6e10889b484bb1d6c0e6410d8f8a04320ffc18303fd091614d8030842729cc01e87690d3616cc1ce81e70ac209140e9416f82de15dc53a416f82de00b441e41d38c22157a0e3c69b145a2834484825d1409061e1e3860b00d105be0b7857714e905be0e386a302de2a0453a84fd0ced05c644181d282df36ac0e386a70ea600b453e8025000e11e401d8e8d078e29fc6fe82f3065e0c741af8457150239e41cd839d08ca118c691829904260a641e3800714fa071c53f832f08f21a9c1798a810ea600b4012831d073e1a8c35281231a46115c231846519c23aac73c835f1bfa36ac76b8cf900763a343338171194e324c0be898f03ba02c434389d314ea307442284fb160622bc341847b034a0ccc6d981f7030e08c4116870114ea198c60e8dab0b8a24543c8865f034e1b640b783fb1c0a387c29383710fc6219c6df8c0705021a441b64213861e301c28182b7046208b43808a75183a198c27d84b9194e0bac4eb843703ba274c05c81a51b6607dc1098e9b0c960eac0ec8386842737f46d58ce10a1629f453f82f306be0c3c603850302f614341098683066638e47558ed719f212f43338019104a324c2ff81be856f001c3a9802d004a071c35382f3078e0adc0c3c45708ca29f423c831d02ca220c0c3833d082e0eac1da808d031a0b7c18f8570861f004447a42eb94ee199a15bca770ccd0a66333818514ed071e3a9802d0e89040e2c0802d0ea61d1201dc10300762a0430687c50afd040e08186a300762a043e2810d14e905be1fd867c820700b43a98744807700ec2bb8a74807700ec0168a7d0d361d4c3a2403b856e29fc14c81031c72001c3538a7f05e633842858e7915021ce422b846308ca26041ce839b075e0e7c1978eab1dae1a6c67c83bd0d4a1a8c0b28dfd078e36ac01d81dd14ea307433189cf02f614344e681230cfe26bc65380691a4626e4118822d0426324c0be8701115e169405c81a508f61a0c0fb8db3066605bc116823105e60a0432d81c7011a10b41d9416f9b7e26447028e1f09ae149c38782110da2194437d88a90fc610bc603825300221802081c2f3000e0a643538a810e72115c23283d513020e7c19783bd0d4a1a8c0b2802d0ea60f1c38d866714ee0d7c0348185046229d41c388e10f82023405881750b8a050c3c8895d034e138c320893301fa0f940b7832102050a6614c82b78aee29d214cc02d0ea61d12112c391053200c2105c3c702ce07320ebc37d00a907162748e04837729f451985b0834b33e423a41a191ca100a07bca830f72273426080f70349057e34486551015001e0038a7f150229d427e86770cd9047e4e789d30172077453b8c910d1216aa020c9d30362211440c40078ea6001c352857b005a1d12003c00710d629d2003c0070aee29d2003ca83000e2a1435380b104ed00ee53b8666804b1ce43a24007950600b401280b10cda05d41c08123000e028c05285b6800f1d4c0168667131e36ac6918c930d0e05f44a1867b108a1a0c54189cd092a26bc3a286a71dae329c75587b91c22))))) (q (q (q (ReplayFast.packedGroup 6 0x21fc07580d5051e26bc495892f099d03560d180b701dd010667c89d3108a01046fe87770d060ccc76b8eab03ba140c6578835139a348c47f838b051e26bc4dc8e79192610a40a840419c2237f453987771b56348c604850303ba329c657883513a62114341833319f23aac53f836f007a27340948dbf160638e41c58e79183a04fc3f080d51baa12f402088251c4a389c6e38327113a052c6d9415199c2202c302414b904610dc0d2413f94e629fc1b7803d1cf237f43bb8dab0d060ccc7558dbf03ba30242818caf106a273447f838b0cfe17844d782a700e6205c4dc88231926138421b868919c20df40db40f785e623fc01e836f045e0a2c1228945034e093c13a830f105612dc0a380f70d2e05241c6840f13121782094c7f50b360a0407fc67f0499039e179836f02c620ac4d5851b1082210c0ba409f94ea004413d857514fa0c7c5398a7f002223fc00c8a7d0d3609ec3b48a3310ba1ebc04f81190132265204fceab0a0607746538caf106a250c22d81bb10a20e2422481670aae15d42348cf705e638e46fe87771b560994670896d1cf233ac6498d010852235c23d868310ee0ccc6d981f70a460d9c04f827f0242166c1ce80ed11d221fc085814a813f36fc04b8dc705be209476b8e051c3e135c38786d10ca21bec7168e111c31006653a858b01fe027c00888ff14e600f40ee8a7f06de37f43bb8dab1812140c6918ca7195e20d44a180191d56199c64984291016112c4e684fd0faa138c2dc88450cda19fc47681850d0615541b984f1066637f4691850303ba162c6538caf106a250c214880b089621146d588ff0f8223844e689b701ce06940fb8db319f229fc3ea82f30cfe1ee41a08ed71d160e2c70885671c3a12045118e790a4e0f3c670846308f604a46df85e113220454702867907be0dc43018867183904a614082a705b20b5c15d865b07661072073c7b90d3628cc073856305f9006628181dd14e6329c65788351286348c00883411dae027c47f8a7f1bfa1ddc6d589cd0cce1ee464984291016112c42286830666006433383ff14e600f42f98128803306940fb813f12d20e242918e11183a37f4604850303ba329c65788351286324c214880b089621146d581a503ee387473c8cf90716259c4b486d9071222d400c8e311c0a084470c8e2d046e175c6498dfd1b56302411184ef19c2219a09fc4c110560fcc35781a7131612ba083c18307e60fa44bd860e81ff004453e866d013e23fc53983c7146603fc4e6831f09c60254073892d0aaa24542c6854681ff29f4519869b11fe29fc1b78183139a1ccc0738167027e05442e583ed032a25ec40440f394fa28cc336869b11fe29cc01e827b0cce238407a8575026e00143d781290e7a02c4079409f94ea03fc53f8011013e23fc12884e281ff29fc00888ff04f619b42ba8a7d0cce1da434d8a73007a2384519885d000a1ebc094873d016203ce257855502161dfa04fc40d02e1004653a84fb002229d204dceab1bfa199c6498ca710ce13ac70384ef1152088c27a889e80b701b40c6401183262a0c53f80f305e6099471c8c090a0605846538caf09fa36fc73c8e8d14e60dbc6fe87771b56077441a894302323aac08389b91682324c214880b0896016c23c81631a4626ac467884519c20c543418db303ee0ccc00886c70136027c0ba401199f211ec4c88e051c3e135c29382110e1e1b447498541183a03fc05b85c30bca0fac61a8011027a0bc439b859d0ab21b6449681fd1d3a071a07fccf914e6348c0ee8c09194e26e4649842908f6083c6d58563168226cc4db8eab09fa36fc6fe866d05e21ac45138a210d961f2c3f188a90df6227c27a8e1109dd016e53e810716822a0c53f82f304ca13f402d86c70cd9016e6fe8a7d1812140c0b08ca7195e077441a8943020e26e464984291016112c3bb8dab19ee340428c83331b7e11a446b8783150603cc08c8eab14fe38e473c83c71dae338423d805b10ee0c746d981f70426371c2e18c35183a109427480fe832729dc333410794fe03cc1798a8314e60dbc083847902c6233c3338dfd14e61ddc6d58161020e348c2818ca7195e077441a8943192610a4405844b108a1a0c1998a8314fe03cc1b782f302c6338431389ab08f20adc0b281191d5600f41328e3909fa36fc73c8e8d078e19b40c282f10d8e0c5467c847b1b6607dc4c88e051c3e135c29382110e1e1b44749854103263024653842908f629cc3f081231baa3074391820f0cbe1f8c0e341938836064c30f81cd016e0634029878c838f3a8c454830c83272a0c0b2847914e60f1c4d7841b030e187c0e68195046206342b089250eb5058e1cd839d061d041e5418a7f05e6099427e8a7d0d36041c64987510c660dfc38c85d50b0a1c4a083cdfd14fa30242818161194e32bc0ee88351286116c53987771b5633dc214880b1a0214641998dbf08d2235c3c1869b150603cc08c8eab14fe0bcc1328e3909fa0dbc08380b70b0a170c1f583b7186a307467089af0cda064c21287eb0e5636cc21e84e91baa18dc7028389106e1b1c76b41079bfa29f42818161194e32bc0ee88351286116c3bb8dab0a320ccc6df846911ae1e0c3b4869b150603cc08c8eab14fe38e473c8e8d078e084c4bf85cd01ea197c1c488511156148c1b38107038d016e53e87690d3611a467b84810b9a) (ReplayFast.packedGroup 6 0x52e00a801b104502ae3058a7f14ee106c036873d0b45007668787471a19006e00e801b0ef902a605080a310a1005605480ab10a1004e00980150ef904fe00880e6825f36ac0fb41179a4618ba086ca7d00221aca085c01101cd03ce54286a70cca156a073ca850d4e123a04cca85145614a2044c3250a250216269814e8053021453e4011802229dc3334011802229cc044809903d600a414b85e8818329fc39a875b031a020c19483168053004404c81e903d602240148a73007a0a140738089002202640f481eb050a29cc01488ff018229fc1b782970aca093c4d284e281cf0a5c1b28273052627343fa80fe8183004404c802914ea1ce4539808903d207ac14280e6813329cc0448a7d14ea1da4014827b11fe004439c809914fe03045398089005229d404c8a7f14fa09f407940c1911e166c05b832f11d21f0451985570e9a1d54037848b033221742c887af0e1621fc44a810b018103562c58718818319e4257409994fa030453e80d4811329d458184fd025e004404c81e903d600a439c8a73078e00f408b8079021a02dc129808907fe089409f84b707fe29cc1b2803d126a1f0433b862b11fe0a9c24c84c5136e26244b285630b26178209fca7f049e1f6a044c0110132348c2818ce102f6077453a8ca7195e20d42d2884509060f1c539812f022e02dc0f48029183a04fc28b8079021a110c12983651c7227346df88ff1d56022453a84fd0cee19b2044cdab14fe37f46d9824f066607dc6e389a50fd21a444d780890fc23754412814b000203bc0ba414b9c0a3b5c43a812906ca058c05687a3028a0efa09fc7390d0204fc3a88718828b118c1d9412f825e29fc3ea8011013207a401489cd14e60f1c01e867f00f200c42b2824f0fb504be0148011013207a439c8a7314ea01e4073c4fb139a1f5433f856d02ea039c36d40998296054471c8dfd005229f4336846919ee27346df88ff03ba004439c8c090a061ddc6918a7509f613f43b4827b0132329c08c8c1d195e04bc7558ce1106a202c1be847b1b5605ec4e281450c5e14641fd8db303ee0ccc21e86931c0a387c26b85270e1e08e416f81bb1dae21443f188a90df61c9c3284151829629fc0148a7509f603ca0a5ca7d0052109c53a4145928627144b5413f9a4630242818caf106a29cc20981a50f1e1d0c3e18436810b192c32f81d904160212097c8af086e324c61a87510b861c62094c40506e5045e0f4888d1161043617f82730cd200c2080cca7181210a4433847b0cc2029c27340d9981229cc41288891ba6375423d82e1102e208c21b40b188f6198421b40298022199c340850302fa250c0ee8c93194e10a4405844b0cba14344b582210a2e19b453a810d1bfa0ccc539802914fe0bcc71c8a83078e04647558ce11a460404014866d14ea04345418ce102323aac00886670d02140c0be894303ba324c65384291016112c32e850d12d6088428b8dfd066629cc53f836105e6061405883c708d2030c06c8db503223b5c71c8e111b5637f421e86931c0a01d2080ca7d19f207ac0f4888d137a22c4000827f183a02dc0ba8e11003236d44cb81911c0a03bc76b807481df1ce421d85350b8103665398d231812329c21483fb08f633dc0f581e903f222340b189bd08fa092460e85fd047d030e50682f10e81021638481e480b310841a5402994e6030c53f836f007a2a0c008873914ea162c3338185010a0ffc1c9863f05120a442b28a7d0ed2158401480590359021675580c31bfa004453a858b0cce1a04539877702fa3024281894303ba324c65384291016112c4b58517066613f427d8a7f06de3a345418739078e19b41798ce1183a045c0088a83018629fc3ea8a7509fa19b40c282f30b1629cc1b7803d0e720f1c3b482130ac2040448483b70aa20dec07b88ed0b0e02141ac80d9067e0cbc09986c104d6117c2328463025204bc3b48b0315061ce40fc80ef09aa05140b3859f082e041a094c33d0bf21d6a080c0110e7229cc53a858b0ed20f1c54180c314fe084c3ea84fd0cda0bcc58185b90aae23b4103855502521ce45188a2502021c62094c92105ce1eec44680ad0371045e53e8cf903d6223423d8d230062083c2b2855f1b6a0004130824f015a09240c8812d1b7e265c70887bb1c3a38142aa85530b0e0bd42938489010a14d432f83191cf210ec196889d1dae1ca436c88230a760dc2083c871125103de2598a7281df045c2ab87690e7207e438c87550b5a1e54266405980b209b2061ca750cda0432060ca330aae1da4336869b0f820a0401e88ff06ca09ec2c8870501de030c06084f701d61f943da837705ee09e43aa832e81df06ec50d885d0fe21e5c2038772813319cc2ea87690d3609ec2c880990aa218b2008ca750022043433640eb938e26cc26340d581aa12a43cf40e7834e23fc2c5803d143620cc0cb84db0ba615d42b081aa81ab20c40ba409f820e245a037c06f14e9004600884fb14e9010670f84d7046e1bec293829a8023004453b8666803330242148a7308f6083a008ca7500220064514851b1082210c0ba4019878e29cc53f80110032027c0738b0306de00f44e6812901ee36fc0ee8503194e32bc41a8e8b1a4638e46d58ed700820f1c5398a7f0022006404f80e716060dbc01e89cd025203dc3dc88ff0d3628cc3b48557063e1ccc04c86e111fe)) (q (ReplayFast.packedGroup 6 0x21a067c60b12390246073806714ea239c53f8a8308f20bcc46784b702ca042c094803d06c20a3c143888d01221a1431381b5027a03b423186970142003c159861f02d61eec0ca8197100a1584069897d01ee05c204dc08d0066039c53f8a8308f20bcc1b0816319c2199c6498c1d015e12dc53a8eab0eee019c691868702f61694422803b013e33e46fe8dab0d060ccc47388cf02ca042c094803d1b7e38e474681dd06a20fbc2f28245050e0a344468091194e189c09e817f01da22bc73c846302ae1a5c18a847b021e36cc0978dc71322381470f84d70a4e1c3c10886d11d26150405080879c2233e40198c1d01ce019c6918a8302ca11e46df8a7f05e60d8474681dd0c3e05a40b586190bfa099c1188197070a30241c1809b010e3892050c0330b72239c305840b082e106c402873d136e19bc3d884f105e21cdc54786b10ac6050c171409f81ce0bcc04c866f0bca1b1c09e8090807736ac71c8ed71cf23844340803a811b1ddc3338c930d0e38e4019806703ba3aac53e8cf7011a3074057894308b6329c457880b050a027c3a08843108205d204fcdab1cf21ddc64980af006633846758d011dae11a471c806703ba3aac65388af013e384401dcdfd0d060ccc6df8db31b8e00ea046cdab19261a1c6df8a0d1dae1a046918ce11cf236cc0bd8dc708b621143c1868302ee384401dcdfd025e00ec04680a91049027e2b98876813302dc19789850ea604fa046cdfd025e3a3401d8825002601fe40e864b035501ee54180b50b6609840f6406794ee199a01fc81d052100ce019849501cd00ce0a380330cce29dc1348295013208bc1b283ff007a019c07382a707460e442b2827304a601ec1ab82b9013d00ce0738a750066286c0a3839f01320e841d183931506079417589350b0600fc0a383931506079403e403f85161ee44738365007a0ffc18782a7139a20bc4038891104211b2019c0e70066105414a82f514fe0d840a38a75013200441d083a305e60484129802f06ae09ac1a0837506f200fc0c1829702be0e442b2808d00f6003419b8485032a25ec39d403f94ea051c1d083a304a629fc1b082f3005e0bd40088033024229dc3198751073e026445b83910aca04ec03f800d066e11fc4dc816d12ce25a41d485fb01c200fc25588bb019e20e42ba80e5054100ce145803303060bd43dc8a7511ce29fc117803d07fe02844a289cd03ca201c2008821044a00cc1ff8a7f007a25140c182f50f7202840f28a7511ce27344038401100a08bc1278361028e0e8c179829d04d6199c09286a301a2285c3aa80e8844b2a1450683a50a9a03941624033851629dc53f814705ee0f1c0f28033072a0e5c112824685ef039c17a8a7f05e6051c1d183a100fa0a7217ac14715060e4c073426b8b160d32119c76d0e89068e14b82b0828f29d40a38a1b122e0bac49a80a11506079404b89cd0cee244431589890931051e145836514ea026453f82eb030608bc01e83ff014207040d3824f128a0fdc54181e501ce23fc03e860b0f72239c17989710b06180440388f5016602d420781e9028d05be473880c821705bc08540a18232039a04cc099092a039a04cca7d0132028453e809903462a0c08c823283472a14516849281e7135413581670c3d026653f8a7d01e60264008895914ea063c4c280b7034503ce53e8a7501e62a0c08c823281e703cc27e8589130908ce53b86668143109c53a403b9bfa381401d8e19014208ca01dce1d0a4e0d9c6fe8e8d1c0a12f426b8e190f561c3c37b884a802300ec00842e791ba1ec440841ff83fe0f442fe42e1878e01a216cc15b12a9080637c82010d720f62158ca830abe0984095429f834e2452010ca7d136200840278564853729f41b7827f05aa1594010416d82da12b2149c8a91c3e135c37d82370a4e21ca092ca750b1600f43dc88dd051e1f5c3cc81250d5e25144e688ff0aaa1c8c2a98a17034e1eb44038599126d049653a858b0f7223741478799128a273447f8553100e1b7c40f881b024903a64828a77007a1ee43578945139a069c3d68807098a208407440d1920a1ee44a289cd0f5a18e44038293103e0494068418f94ea162c0c7429394ea04741fc854d08fd049653a87670a5e049426042919c2206aa144c28110c90a1653e8cf708d20f2a0d1c35f05e6068c017829e84af15dc12b88ec84fb15ec2e7416b94fa11e40b2856511be01c4010855f004e05aa13cc35f133109d66538867085e3434687801d0fc61c7c428414594fa0b942ed82e911060514028426d88321aec0c2425d809e188212bc7dd134d09463dc89cd0cda1e2c04a82dd0aaa1fa426e874b02e9093622087c502e90926220866d0d790916304880d0f761ada112c393150a1a9c2cb8398841f18c407e837e83ff17f41eb88a683cb001c08541db831a065439d415f87fa0dca042c69b0ed2158200bc503195e021421b815f002d071e1fa83fa828f04ac1c88149028d06ee1b1848d06a906ae28b812f066611c200dc82502c2005400d81aa8373329c6df80190fc6006c0dbcdbf0fc6040400a8618829730245398161104a052c21741ad8d0e053c4a1844b194e0c820d5c823047d066639b8718832f1aa445c406b847a01ac09a41938bda151423f4171950229dc261818d110212b2088c93b0222121a0b0cdb51b8e1a4a0a8c0a90fc5) (q (ReplayFast.packedGroup 6 0x2ac036855511da13c41148561031a1db42688e7904020f1c1b882451dae045417186b0810f247424e403f8c3200fa030c58b11ba065447184850cda19bc2ed855300c2245203dc8dd0faa0914333803d1506059423c8a7f123a182c20d806d100a1cf40c687bb055206cc0ae83e2803f007c0e6406f806600a43338067007a29d42c58a83000a059407384790faa237453f8361010a079c0c78207078e042c07b8213069202ac2d3810680b300f42c5869b0cde02141db824105f1001653e8a750ca629fc1b0802914fa2a0c53a82070066019c2c5808503ce23740c7810d0692141c073848d078e1a6c06a86670faa00f41d38213048204cc09880050b0e102c566882d08ba02aa01fce1103e100ee6048ca71bfa3a3454181dd19c204041b884f31d363a7430b83dd02b619c402c402981ce29fc1798a8300ce00ec1cf89091216021c05980b5012200a423c809b0346159434284a305861a5c01f875304a900fe0438067012200ec1cf890914fe2a0c01480e7127a09b405a809b0aca02cc34281a302ae04d4179807b0832124423c82c309461cfc1b0803f059a0e1a01fc08303361d6c0ce81268053021c691806703ba30744e7803314ea02dc0488ca7195e20d453e8667192610a4405862f1bfa250c22d8845150633dc2348653014206442878517066600ec0f380850aae1da434d841912123b5c71c8a7f1d1a3aac37388e7007e26143e6887100de23ac19d8343005239e449c8e05104a302420c8a7f06c2077401e80f719c208f40df82d304be17f2048c667194e0242050c1dd1b6a15cc1fd408780760e7c0738a7f05e60d8404380a10e7e0b2c16083528143039c53f80871506106401d890d12160e7c1b0806714fa29d439b886b010a079c002ca7d0aae1da434d8a8311ce26143e6864510e2169c2838135000a175407940919b5600ec4848ce100ce077460e89cf195e20d46758d23192622bc0eb8090810f00ec4848dab0cce021a04fc2b9054d026e541839b04c101d6006855e8077039c0338075007629fc541827f050200f453e8419011202cc2d982530d0a1cfc25182b5059a0aa40cf8386811329fc4478491093a29fc1798361111e163c246808880eb00cc0738a7f007600fc248848d15061064179836100ce00f4140807501361cf441f82a70b660ad439f40759bfa00ec0198d2300ce07743338c93035a21143bb8ca708520c5428b833319c219bc23486e719ee11ec1fd8db5032236ac21e88251c0a38e47558e1100ea3b5c33680c2813729fc1798361077626140c280b70b1e02261ba82d1070e01fe060875b011100fe07382f306c202642e8403b8066039c01d866719261a1c60e80af128629d44738067091a124473c87771b5600fc6918e391bfa07747558ca7115e202c22588450d060ccc04d866f00fe030c336407f8066019c3338dab1926307465388af062a348c34380af12860774405844b108a1ddc71c8eab1dae384403f409b99f2069404d80670939026e04886a7088e113404d860b013e1d4c18185770cda05d43a281230f6200b4402409f9b7e36cc6e38687015e250c0ee8ca7115e202c22588451bfa04bc7468a831812052c6708e050372387c26b88a90a4e1c3c10886fb0da239fc7498e910a823a9444f842b0672053427684111d3e3a6c74e861707b625dc28481ff0c32056c3388954813736fc03381dd194e22bc05781a51b66371c34389431016112c4228dfd025e33e43bb868306662a0c0b2803301ce11e47468eab00e2003c30f822d032e07fc604814b085e338470281b71c3e135c45485270e1e084437d86d11cfe3a4c74885411d4a227c2158339029a13b42088e9f1d3a185c1ec89770a121bac30c82d88123324c3438c1d015e250c03381dd115e202c22588450eee38e40198eab1dae384403f408d847e20944ea407f9bfa1a0c1998dbf1b66371c03f40879bfa1ddc6918c930d0e05f44a1806703ba00cc65384291016112c4228683066636fc71c8eab1dae0c546d98dc71c2201fe6fe812f1cf23a3403a8e05104a004c054807e807f29f401f8a0d0e82210c4208174807f199c6d58d2319261a1c0be894308b621144498ed71cf237f434183331b7e00cc6498e391d1a3aac6538429062a04bc6d98dc7010e209400980a90c9600fa043ce391bfa38147088074807700cc0738a7f05e60d8454180671d56199c64986870eee00f4094808d021611e40b281631a4612dc670817b14ea307447380af0b4a211401d809f013602cc05a80b70122021c00080ad049e1eec15581850cda19bc0ba82f10aa61ab40778723110a121418c8145065a06540678806810f00cc0738a7f05e6199c04683611506058c755877700ce348c649868708f233840bd8c1d015e1694422803b096e29d404f809b016602d405b8091088637f467c8ca7115e0c540978dbf03ba11ec6d58db31322381470f84d70d060ccc2938e390e1e08e473c86d11d1a3a4c2a088e7119e05940858129007a26ec2b28685027a03b431381570d2e118c04381230606154c60481b9090a22a40ca86fb00e2220c282840b082e1df470888a702e613bc00e8234810f3a3407380671a46324c343817b183a02bc2d288451bfa33e465388af062a04bc6df81dd08f636cc4c88e051c3e135c3878e790da23a4c6e38a7511ce2a0c12280a1021e) (ReplayFast.packedGroup 6 0x381449c8e8b0832254424e867f013e193a01dc7b50efd00be0198005007e29f42ab87690f82039c008803b000a00cc073801114fa1a6c2ab87690b2200e41798361111e00bc0c7403f91fe26cc4e389ae807729f405b832f0eaa044201cc7c111fe273447389af136e062a018c0530b76037c014c0430b6900160028a750f8a11040ba401f8666148a002ca8300ce039c53f836105e600a400282970832007c01c8a7d013600ec352803101ce019c53f836105e600a400282971506106400f803914fa026c53a803b0d4a1a9c336856502ca11e4022849d066e05ac01f83d504ca23ec1a4807480771d4c541818501ae05aa01cc65314e900c64858174803f007c48580310d4a05d2018c01f121a242c484839f00521f5453a858b1506001420c8067052e039c53f82f30062007c0148a75007229fa018ca7d08f2026c136873f127a15940f682cd069218840ca82990ac219bc0ba85dd11da161c09a805301c5007e60485030cba019c0ee80290066329c6578835128614343ea80050dce29d45418419052e039c53f82f306c237f47468eab0cce324c214880b0896007c35386a30d4a1a6c76b8a7d19f202e46d5809b04da3074110803d05021a0c73c8d23062a0b54670833303ee36cc10c8019087a20947028e1f0a4e12740b5822d046219bc48a8791034e208c3f486db03fa0b5c20283d906e1007e0338005052e039c53f8361005229d400f8a7d013615942c58a8304da11e420c82f3007a12740b5819501ae15842b482430abe24fc0ab813501060eba00fc0330cce162c0338985010a079c1dd813f0e7a0d144c64005805229d400f80051216017c3528174800b00a40738067000a007c3368a750ca6162c54188dd14fe00ec39c805b0b660e740478045066e237c006855f027200c402c825680b700ec35286a70e72039c0028a75003e194c541816508f200a453f82f305860f5401f8883005200ec01980e714fe0bcc541800513020d14033816508f21f5446e8061078e061c02d84d080c301ec24e405f838605d202cc5a903e501162c588dd00b213f4016804504ad016617d872e808b16a4245403f8cda1d4c2c587d511ba06542e4866f04ae1e442d785a90b6e0dec3188897041100ee01980290faa16e40738067000a007c3368a750ca61d4c2c58a8311ba29fc1798361030a07240e180d70e8a19bc0ba876d005a095c48a80010f620b1c46088c9034e18d43058a91043e05ac508820f051a103c3f4401f94fe00a40198067000a29d400f803919f2242476b8c1d1a46140c670817b03ba329c65788350b4a21143bb8dbf1bfa3aac3338c9308520c540978517066600640b08e051c3e149c01f86610e1a39e46d5803a807f00cc03380051a46140c670817b03ba00a46538caf106a16944228dfd0cce324c2148315025e1ddc28b83331b7e29d460e8a7f003e00e467c801902c2381470f852712123b5c7558e791b5633846df8dfd1d1a07740dc83711d363a7430b874912ee22d400186d9007500e603380590692026200fcc1d0066019c0028d231812140c5418ce102f607746538caf106a1694422877714ea36fc6fe8e8d1d56199c6498429062a04bc28b833300de33e400c81611c0a387c26b85271cf2084400f86a71dae36ac0dc88a906e208dc74d8e9d0c2e18741ee89770d9e22d4338803e803f2a0c073801f0b6601bc002816508f200a453f836100ce01140418038808b039c541801f073a001404785b300ce00f40148a750b161f5453f836100be065406b82990ac215a4336866f0482074c2c383c7025a0184022405f81ce2a0c00f839d000a023c0378067007a29d40b2847900521f5453f805f0272060401883c700da182c20d8649058e19b439e812d0aaa0aa439185da80db29fc0e7818d078a09e202fca8307361f5453f82f306c2157c24e816b0276106c336866f053e2692022c7b102dd007e03780e71506001423c802914fe0bcc033801f008a1ce44c0805306921e32022ca7f06c200cc07382f3003e39e4041870d0cc2019c0028d230a062a0c670817b03ba00a46538caf106a16944228dfd0cce324c2148315025e1ddc28b83331b7e29d460e806f19f200640b08e051c3e149c3ea85b90b16059423c88dd1d56158c0c2866d0cde15544768039016a0d240858245022a36ac01d8ed70d62288451382e30cf21d5420d80d702d601c421d894880731e3406d80d70089007e01980e700ce00146918c090a062a0c670817b03ba329c65788350b4a21146fe8667192610a418a812f0eee145c1998dbf14ea30740378cf9003205847028e1f0a4e29fc26b847905e63a34755801f0e721a9c4c082c31dae12342488e7908c636ac10881b911520dc411b8e9b1d3a0f9c3a4861d12ee1b3c4538013007d007e033803d005229d400280330faa237453f836101ce007c1a3834902160914030849d00f5007e01980290cce019c01e8a750b162a0c002816501ce11e43ea88dd14fe0d84036819501ae0a642b083a7015600e430f805f031a007c09a406d8066039c03380051a4630740378cf90052077453a866719262a0c6708a7f02ca36ac0dc858b0ac6140c0bd8ca7195e20d42d288451bfa10a418a812f0eee145c1998dbf003205847028e1f0a4e1f542dc803d08f223747468eab010e182c20b841b030a19b4337873d136e)))) (q (q (ReplayFast.packedGroup 6 0x66019800511fe019c01e87b9139a039c53f82f306c200343a989af0cfe19b44db81850cde00e453a87c10aee244427f88e7078e001c008802d091a12444e188d50e8a29f43c0801914fa059423c88e7007a29fc179836100f20e7425185c5123223ec34b83d50872069c0a282a28033269415381a705ca10042e28919098a00ec1ea830711f50036006801914ea11043e98174803707bc41a401994ea29fc6fe806700360a5c006828f0066039c0178d230a0600141c581dd1d56329c65788350062250c05980b7183a36ac3bb846b1cf2011467c867b108a1a0c1998667192610a40d28db303ee006421e88250faa1fd43f987d30fb2381471c81750cda154c01c84851dae065449c8e8b0832012a00cc1dd0031012e01e827f0d0a0a6a022c01b001a00c405b87f5130900c600687d50036039c033802f0081006e00687d314ea006c2208174803700344c386671926329c214831519c200cc0738005001a1f6447f866d00723b5c0228491091a36fc6d58db31b8e37f4033802f1a460774604803114ea199c64981ad108a04bc3e981750aa61ddc341833314fe061417980b7194e239c73c8c1d0faa38e41b28eab0036381470f84d70a4e1c3c10886d10ca21bec45481b919f22614042888b0fc237543f1823f1866213405380bd007615d4440816c808b36fc0198dab1b66371c6fe8067005e348c0ee803114ea199c64981ad108a04bc3bb86830666329c0068e79183a1f5471c8eab013233e40a58e051c3e135c293870f0422338436881b9037a1942018c00d0fa600c453a844102e900c66df8033000a36ac033802f0cce324c6048a75194e10a40a78ce1062a36cc6e38dfd1a46140c4a185a5108a04bc3bb8683066600341b28e790faa13643e987d91c72077475581750cda154c2c280391dae307400d8e051c3e135c293870f04221b4432886fb115206e467c87690f9a021444585a7103a38b47088e18801b0014006879f14ea11040ba400d81ce019c0028a7f06c229d40068045007a0a040188349002227343dc87850cfe1dca018c00d14fe0d840338005005e039c53a8297008a00f414082d511fe199c2c580530e7a011c16d82a70096069c127822b044e08a4042856508ee00c409a866d030a19bc0ac85550ade1ad43c040538066001447f804500ad00666498ce100310116002800d0502019c01e80e714fe0bcc1b0802f139a0614021867f06aa06ec1538491057e0af416b803b070d010e4e680fe808329fc2c782cf011100ee03f8a7e801b00140198a750f8229fc1b0803f01ce019c47f8097139a1ee448889af09fe19fc01e8011136e0614336800d0b1623b42aa8345022a1f6c15381a709ba100429587810ac50036002803301ce29d44e689110022025c336803900ce19fc01e88ff135e26e453f818509e2124424687b909fe0bcc1b0802f1c72003405a83430676269403982a7049e0b94174856511e203044e081b308e6118c02e8458801b019c0178a75000a00cc4e68c1d1bfa1ddc6d58d2303ba23fc4d789b9192606b442286830666025c33680391dae39e465384291b7e3aac67083151b6604bc6e3803b1b7e00cc0028dab14ea329c60488ff139a26bc4dc8c930852039c4888067005e29fc18a8db31b8e33843dc867f078e061460e8dfd0eee348c0ee81ad108a1a0c1998783012e19b401c8ed7136e00f447387710f8200fc755869b1466214c3b485570e0618ec1c4804103aa11f40788699036607e40cc8149001a000443140419bfa1f0c338808c807733e40dc80d91c0e0a4a01cc6a70d1900be336802f14ea1104091800508821e7c0ba402f800a29f4336869b00ce29fc53a87690aae164401780390b1622cc38d80850c9a00f436086f5048100e6019806703ba00146fe8a75005e140c6538caf106a250c22d8a7d0d36155c3b48591146603d413d8851089211a467b88ff07163aac71c8d231126211401c832f0ea21b0c35f8ce1192633ac214862f08f6145c1fd83331b6a06446d5843d1cf22094702866f130e0b7c2568ed7129e078201cc50300ce07740028a75194e32bc41a894308b600cc0738a7f05e600bc1478d23108a224c6fe80391c7229f434d8769146603d413d885108920d84336846919ee0e2c755888f06a61234248866711d20dd43378c9305be10a476b880b0c5e145c1998dab007a36cc0fb8e7905aa3384060847b07f610f44128e0512723a2c20c8953093a082c3118105119500e62818ca7195e20d44a1845b14fa1a6c51980f504f62144336846919ee3aac6df80970faa1f4c16f8dab1c72066473c8ed70eee348c3a8851d108a324c67083330f0610a4675847b1156045c1fd8db3132e1f8c70283b9008100be53e869b14ea155c00287690b2228cc07a827b00661f0453f83610cda23fc01c803f005e29f4337869b0aae1da42c887c111c2162c06a88ed0c7a1d54360891f0bee05d4089803a805f00bc05b832f0eaa1b0c35f85f711b219142458575026e047408d87af097e069c02384ac805f37f4281806703ba001453a8ca7195e20d44a1845b0066039c53f802f1a4621142878a7d0cce324c214880b0c5e145c199866f05be3b5c248848d0d36155c3b48591007228cc22482f306c211a467b838b1d5638e46d5803d0502163c6d981f71cf20b541ba8ce1018211ec1fd843d0d26) (q (ReplayFast.packedGroup 6 0x15bc2e487010d4a19bc02987910db1040e54180c101a629f423c8a7314ea29ec1248a7f001223842bc80650dfe39e46fe8a790cc630746038ca700f603546918cf901ee338404287ef025e140c00d8943007a19ec02c8dbf11860adc6d5861b01ea03cc0ee8667192610bc0e28089042202fc27987530e2e031c3ea85b90cda05947468883020200b427d84fd010e1d142aa87810e52167436c8052820303040698a8314f2237c19b8a7d08f20594441800914f629cc53a8579194e33e43318c1d1d1a301c0da82fb061217b43b6872907be014a032ca7314ea29ec1248a7f0182034c53e80ff05e629cc53a80d314f229ec0048a83018229f423c824914fe10643a9866d0af2059415b89ab08ae0e74232846305020d7c079803300e2019411682310ade196c352866f0fd2069c48a406594f22a0c20c8a7d02ca11e410688830022029c09a875700ca0d5c164830081ff1d4c0f481eb0cce02bc0538a7681e729dc3334009950220ec53a88e114f629cc2bc89090faa16e445e88c911821a9c00480fe80a7108402980f281ff242406481c9152100263b6800881ef006c1b440ed9d3e03b207ace11008103c63fd8037011203c2031c0e7115617ac38782390ffa1fec70c86fd10aa14f401d806303e901761b3870f00b901b6387808d00d903ce45f806c80e714cc3fd803b011201ca036c8550a7a00ec0a68063806e018c03640738e1e01cc0a640f18da603a202ec79b008e00e4074805c81570c4402140738f3603a401b40439c32010c387879b00e600ec0fa803701d201b43d580ab0c2503be12d823f1b6a06fa02fc50300be29e2036cea500d903b6752843e80733a8c01c40e99d4601b2073cdb5133d039675587fe80773aac01d40e39d5613e2020c51f00810386199804081bf147c29140dd9016112a06dc4e90f7d03662748e0681af15dc0ca87448043008453c40d58036047a047ca33011d02160428a7881a729cc53a865314f503463298a7480b3088402c40c9940e288450240c7919226dc25240c594fe286c1c7405b9d46016a061c393122d03060608a7a80a7384402940c181ce2a0205fcdbf085e128403a40b7850202da05ece9b1d3a185c4bb894c81731f140d440b199f229f410c813501620fea04dca770cd501ae74d8e9d0c2e026c4bb806a816f215c13c82188037006c53c40b59d363a741a783db12ee186403a40b394e614fc319896d09ca26b2057c1950d520092056ce1100cd02ae37b86fc814f29e4541825d05610286354856e813f2834336869481373a6c3a483ad110502660ee8a7681231bf4125808c811f1a6c383863b0c51023627988f6811321b40214067918e019c45f408794ea23842e24085980e307403d84de810719bc13b407f82f600f203bcc0714e629d460e807680f7301c4ec8a7280f30584702406b8006253202dc06b00b501de33181fc80eb36ac0fe4073808e14f41c58e8c80cf019c40e4071878a09e2037ca851076244c24b405f80be053a036ceab0855016e21f805a80d7192c40e833080c739e4309405b8072016a007ca8302ca11e4007861f00c5019e0a884ee800b001454040618406205433a405f8caa26fa02ec0370299015e0f1800300ad016e01b81f4803702bc32a801a808b39fc02240599b561a0a02bce251c4e177c195832303bd014e2108e2f03e1012e7168222808f1b4429b40458da23a52021ce1f1c65010670e8524807b1974286400b8016143201dced70a8500e676b8500806f3b5c11d402188320082019c26d14f100c64ae812c805f160426440238d4a09f200cc7d105cd00463108a78801b085c0a78688800b001453a824c800b003400c80050fba1f7c3c0805f14e9001600c89870cde19b43338067030a004453f8361051e003401180c705aa032405f80c501ce0bcc53a886b14fa15dc3a9800511fe1fd43f987d30246064c3c085530ade11fc0ac85ef00d615d4257816d034e1a5c3f4831306d61b7415d875b09220d52011c0e70022019c0068a7510d629f4020401994ea008c002800d00320044333806701ce12740648281007a29fc1798361139a010c33f835503760a9c0d78491005d006600c802314e900be16b803a804700cc00680670cda00441408a7f06c2001447f825100ae025408180470aaa008a00cc0110502019c01e800501ce29fc179836100860a22008c0e714fe0bcc1b0800d0ea6001447f89cd0f7200bc00c80b7018a29d404b88e700221f4c3c08745130e05d401685530326201c2cc8575095e05b4084863112990046017801914ea003406480050cce019c01e87b9139a039c53f82f306c219fc48884ff030a00440d7848d09220d0c01d82e5054d00be0338005007a2734006875301ce01f42c087d5012a0044016867f0cda15541a287450fb6008e26e8780803300cc00288ff0cce324c34387771b561ee44e68dbf01ce29fc17983611bfa00343a9838b00ce07747558e3900320a3c3e987d90ec613641a987811cf212342488d23194e05f44a18a750f8215dc435818503921d14336898702ea29f433d802d0072154c2988845100e3b5c3418333183a064c23f8599115e15d40d284af025e36cc0d381091b8e1a443f4835b01f200ec6fe83d51422285c18d87cb0b2601dc4128807070638141e3838512720e1c1778e8b159a0bb406e8023006d) (ReplayFast.packedGroup 6 0x34c53e8e79180e30745398a750cc629e467c8ca700f603dc691806103ba0154281801b128619ec4228667192610bc073812f0362145c2bb816508f20834441800f1b7e1ff407a836711ce3a340da85ef0bda02f43948072802329fc01187c502e9003e5418a7d14f2059423c841905020044019804f05a2003c2af875710d1004e53a88e70182034c5418a7911be0cdc53e816508f2301c5398663183a006c2818d230362250c33d884519f2329c03d80f700c2077402a851700a229ec2bb80091c723a340158c93085e007c603850314e629d43318c1d0036250c069867b1a46211453e8a7919f2329c03d80f700c2077402a802b192610bc07388e701822a0c0d8851700a229ec2bb80091c7211e474682f306be0c7473c839d004e33840098dbf0ffa36ac06d80bf1c220364020401f94fe37ec23380230f8a04bc6d5801f0792071444d870f0472055409684fd036a39e42f68e110085014e073812f01ea0d9c299803b03ea00dc074879b0e1e02246d581c4805703040698a8314f2237c19b8a7b14e6014c0698a7d180e30745398a750cc629e467c8ca700f603dc691806103ba0154281801b128619ec42280c1001215dc53d8753137218cc0158dbf150611e40288165041a338404288e7110606c428b8e391d1a0bcc18e82b70e2e39e4013896d016637f409780651c4a389c0c488a31c22186439480e107f60d9c0554065803e0d9c299803b03ea00dc074879b0e1e38442f540499bfa1fea015ca79150629f4008804f0832059423c820d11060124007839d04e6157c1cf828111be00ac38b8013059212b412c84c30601018653b866680a729fc01180b880a329cc53d875314ea15dc54180d314fa29e40b280c108f20c0c35388b90cce19b43a2866f02ea29dc01682f1030a014c2298451087603fc47387c502461ec453f85f1100a0d7c02880ce80a7242453d86a714e61d4c53a85770cda19bc17880c914f20c0c0ba8745005a08cc0e480d314fa22e45068a8302ca030423c88df066e239c091859d061206d42dc8a910cf217bc07c85a102a50106044870f0f3603a40208e1906ce14cc07181f501ca3a7c0488612804f29f453c81651d3601ac1d582e080272a0c53e8a7902ca11e405387570ba100265408a7b14e629d42bc8a8301a629f453c8165018211e4124866d0ea629fc03280f300e2002439c84450866270c05780ff03860614016866f0e3605d416383b706be182c48a891d12b61aaa004ca73018229d453d8071180e140c3318c1d0036250c069867b007a29e4653807b01aa088453e8cf901ee348c2bc80f303ba015428b82491bfa1d4c33688e100123a340138e791b7e04bc3ea88c30cce324c21787fd01ea36ac03081c5032a035c04480870b921a94108865f0cde05d42998555076e167401d86d9029a00dc074879b19c202fc279801300a501865418a7314ea29ec124800901a629f4060847914f205942bc88e100e2009c3ea8093073e338446f8337110608346fe8663183a301c653807b01aa33e407b8d2301e6077402a812f0a06006c4a1867b007a088428b8dbf1186199c649842f0ffa03d473c875301163a346d58081038a02fc0da82fb048a022427985ef0bda1db403082110e52343c029409394e629d453d82491bfa29e40698663183a301c653807b01aa29f467c80f71a4603cc0ee8055018201c4013812f0a06006c4a1867b007a088428b8dbf118623843ea8667192610bc3fe80f51cf21d4c04585b91b5602040e28ce1011202fc10884f30201004e00980ac8117285c063408194e629d453d82491bfa030403880271b7e034c53e8c07183a198c53c8cf9194e01ec07b8d230af203cc0ee8055150611e40b28667192610bc3fe8dab038a002467080bf09e639e406a812f0a06006c4a1867b007a088428b88c301ea022410888831d1a0f1c01684fb010e061439481d100a6076410e407184920bcc53f4027950629ec0698a7d14e629d42bc80f30066030453c841900ca092453f87530cda23840b28479004e0654049822d01ae021c352866f0e360edc3c88281066a123403889150c82069c0a087e9026a0ad432d805101160c02013ca830012034c53e8a7314ea29ec1248a7f1cf215e4079803314f210642358c070a06198c60e801b128619ec01e8ca700f603541108cf901ee348c0ee80550a2e01946fe88e102ca030423c8e8d041a237c4418011001e0f1c0278431036a157c2f780271b5602dc40e86151c2207dc00f85eb0cce02041088c930602338421780ef00ee1bcc0e284f300a503ce53b866680cb29cc53a8a7b049237f43a9866d1a46002453c80d30cc630746038ca700f603542bc8cf901ee2a0c53e85030036250c33d803d1d1a01946df80590faa33840428e790fde04bc46180f30e72199c05780250392070c53b8c930cde05d424e876d005a36ac0ee842f017e0edc47682c70c36071427985b911922304305897d01ea02241ef8a91043e08440298a110ce218c44b984ac81e701946df8a7901a629cc53a8663183a301c653807b14f603546918cf901ee030453e8a8308f215e4470800919c202143f788c3049237f40978a7f0dfe39e43ea85030036250c01e867b00b21d4c3368e8d056e115c079866708ca118c6d581dd1926186c21780bf01ea071427980890422040c0ca822d0462))) (q (ReplayFast.packedGroup 6 0xd42b2812b027605d43c887b513ba00543ba81b4802729f4009402794ee199a00dc0030716301c281801b0362250c33d88450a2e23e41b3853303ee17ac387879b004e184c37e8e19001e008c3334029950a1a9c0018082804b00e43098024804f00e4012c0ed004900160028a78804b00dc0a640218c96016a00fc7610115007653d8a730eba14fc04d841f0f8a1e0200cc9cd0005002e005801180be252a004c5eb0112119c024400194f62a040048a7900220004539800311fe15f4336871b0cce29dc00e858105020d7c41e866f02ea00b401881a70fd20b744e68018802729cc2be80030cda1c6c53a8207011e05d41d4883901390006004801d0022000c3ea866d14e6160446e835f11fe138c39e809505021a2c3338a7705b6155445e88c10cb201bc01787b9139a29f453c875314ea1f0400087390d4a1cbc3c080310f2216dc26e8931126624b40a080fd13ba04d402683e50b6a0cdc18240018012007400880030faa19b4539835f11fe138c39e809505021a2c3338a77093a1ee44e68a7900de1d4c0e180a1006205d40d38001055a008416e80070f09002653980d1002229cc3a985811b5636fc6038ca700be000c3338c930852140c4a18a7914ee077406e8c1d14ea198c00682af0f0600f402c807d005a021c3ea88dd11fe02543368555117a23040d086591bfa138c39e801d06be00fc4e687b90ee21ea4003806f005e39e4045838b068229f467c802502ca11e41ef87ed03f6186c0fb80f51a461d141fd80090d4a1e0404480310f2213741088931126616dc44380fd103a004c53a8a730bb601341f282090609004e6e987e309e6384403384ef002500760088a730cb229fa008c01114e6194c53a40118022199c53b40119a46301c2818c1d14e629d4331801b13a62114653807b14f2005c333802301ce324c0d88517003e11ac0018a8100520e2c73c8cf914fa007471c8dab0792072c0138dfd01ea1fec008836701121c3c023803b029a00dc07480451d1638e46fe808d1b56329c0ee8033016e338403b40278cde19b42208548803f36fc54080031b56348c60385030cce324c0a789d3108a1e0c013805914f207745398029071639e467c8e3914ea30740bc8663003e06946538dfd0c3610bc09781c501ea02241b3870f008e00ec0a6803701d201140468ce104e900a633786a7013d007e00180970882007a00ec01d0cdd009e670807e804733e453b8c9303ba10ba00bc01b19f229f400b8099034900765398a7f1502055453f8a811436000c53a8441070229cc2bb87c10a7e1d4c131812d06ba00743c988cd0b0612d41d4827104de02ec06580cd076203ac479401f94e61f140aa812c803b29cc53f853f018a264a009c04b008e01140094015950227741024013807603a401b814c80131fec0048dd5002a071a007c3c9038900266df80788007000c0608a8314f2046453b866680072a040698c0714e629d43318c1d0036140c69181b1128619ec4228a7919f2329c03d80f7018229f40078ce1010a1fbc28b8a7b0012014471c8a831d1a004c6df88c3003e000c53a84410f8a05d2001cdfd000604bc24684910cce29dc64981dd1cf203d41b3801d085e1bac37882151b5601d40e2808900d900763fd8011011202d40364003801229ec00780131b7e301c2818a7314ea198c60e801b1286034c33d8d23108a29e467c8ca700f603dc67080850fde37f40978051150639e446188e70362145c3a98577004a00b471c8e8d01ea0d9c01181dd003a3a6c74e8617017a0f741ed815b000602a40588e1100c5008e53b8666803f36fc6d5861a803b014c29983fb00763434687801d03ea1c7c42880f08027034c53e80c114e603fa007ca7314f61d4c53a8577001e06543a286a5003e29d45398577001e065447385c50b92197c53d87530e8a1a9453c80d314fa08c41168c070cc6307400d85031a4606c44a1867b108a33e4653807b01ee01840ee80550a2e01440048e391506030423c8e8d05e60d7c73c8013091a199c6498175085e1f140738dfd004629ec539875314ea15dc00781950e8a1a9400481750f8a37f460385030cc6307400d894301a619ec691884514f233e4653807b01ee01840ee80550cce324c21780e700a239e447385c50b92197c0d885171c723a3423580111b560f22011cdbf0ffa0044394870108c60ca410d8029062d007e53f87c502e9004e54180510182002417980d314fa39e453a8a730aee003c0ca88e70b8a172432f8a7b14f208c41168c070cc6307400d85031a4606c44a1867b108a33e4653807b01ee01840ee80550a2e38e423c8e8d056e1c5c22b8ce108ca118c04287010026039c00f8dab0791007e0e580531bfa119c06f83670a6600ec0fa803701d21e6c3878e110bd5004e21783fb192625b436c401183961fec07a808900b9003e0698a7314f229ec0608a8311be0cdc0088a7301a629e40608a7b1506237c19b800f00461f140ba400f9a4629e403081dd194e307460380d319f229f45398a750cc6030453d80090026199c649842f00f603dc02a85771506059423c820d1106003c6df87fd00a239e4281801b128619ec42280e70922123447381b10a2e38e47468dfd025e338407a8367003e0f1c0168069030a1714205833d0e52015c3fd889b1b5602fc036401f801238e454180510182) (q (ReplayFast.packedGroup 4 0x29fc0008007023229dc00e8a80800f29cc0038a75000600244e6800b1221003653c8001001a046453b8666801b0024000828b05e612541af873100061ee4539800700322014005c0011345002600080290026125471c800314f2329c0058a81000229e400a83ff180e329c691828314e629d44358663183a0d7c6d5868b0cce008c0048dfd08821f140ba400994f2004c000802902323a2c73c8e391c22301c6918a7314ea198c653807b10d6307400b80d508aa11ac1e481cb00121c3c3cd80030716017c28181b10a2e03d41b3853311fe003c70c866f0cda00345148962801b00040098e3914f210545398029092a1e7453a886b14fa03ec08c8e8b1cf2001c0c18c071a46198c653807b183a005c70880210146029400d83b10dee076a005ca7f1bf6119c2f3866701863a2c5408e7914ea30741c58dab1c22301c0088c930852017c53b81dd01ba002c28a8a730cc60034157868311f20d9c2998d2310d6069401181f7001e17ac70c870f0dfa1e6c012401594ee199a009ca73002629fc3368a7508821af2009c029000212545408013000200a453c802703820e8c1d0839f14e60a0c1ff868f000e19b453a8001132a262c4d1866f14e62a0400f83ff0b0200a4141800311c21f0447682f306be23042ae830b095e12ec0d38167054a) (ReplayFast.packedGroup 0 0xa7b000a000454286a70006020a000ca79001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000809000080048000000000000000010084020000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000809000080048000000000000000010084020000410000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000809000080048000000000000000010084020000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 77, 86, 91, 100, 171, 174, 187, 204, 207, 215, 235, 250] 0x400080000809000080048000000000000000010084020000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j13.mp hpred)
