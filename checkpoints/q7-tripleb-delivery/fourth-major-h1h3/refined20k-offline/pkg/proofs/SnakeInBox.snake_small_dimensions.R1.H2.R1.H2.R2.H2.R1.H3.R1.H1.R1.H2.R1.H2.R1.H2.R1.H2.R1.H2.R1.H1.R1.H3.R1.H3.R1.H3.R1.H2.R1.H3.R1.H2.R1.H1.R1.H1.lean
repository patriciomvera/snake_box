import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a224447889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14e29451883) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e434859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14227c1081f)) (.fork (leaf 0x1101b1) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e27c4781f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10f1dd)) (.fork (leaf 0x13623c45883) (leaf 0x134838))) (.fork (.fork (leaf 0x109151) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc59897) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x103145) (leaf 0x5)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120890))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644a889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1942a835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x10e18d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f636c5d89b)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb5563234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12e25449883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436851) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1111c5)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x10d1ef)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d439835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x18620c21803)) (.fork (leaf 0x1622b45588d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15a2744888d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c48851)) (.fork (leaf 0xe618c29833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x101147) (leaf 0x5b036)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d232463889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ea2d459835) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x17627c4e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x130830))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce39471863)) (.fork (leaf 0x19e27c4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16228448889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de33c4784f)) (.fork (leaf 0x108a0f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2d459893) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xea19431845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c237c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x101153) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc53897) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba15426845)) (.fork (leaf 0x1722d459835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1a433847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844f821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2444788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1101b9)) (.fork (leaf 0x1021842e859) (leaf 0x11b806))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f470881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744d895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021fc3b85f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x19222424809)) (.fork (leaf 0x1622b45288d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1be35c4f897)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x73066)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b234464889)) (.fork (leaf 0xde1b435863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd219c32863)) (.fork (leaf 0x16a2944a835) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844e821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x11218f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1be36c678cb)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc4c839)) (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394718c5)) (.fork (leaf 0x16224446889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x110a1f)) (.fork (leaf 0x15629c51883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61cc35863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16e27c4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xd618c2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623c45883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xce19431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744681d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722dc1c837)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1161bf)) (.fork (leaf 0xee1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ea1d432835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8a1)) (.fork (leaf 0x11218d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a839)) (.fork (leaf 0x10aa13) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239462865)) (.fork (leaf 0x13625c49883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c434851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x114a27)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62d459893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca19422825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x115197) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x15a2ac4682d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba3544e895)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x10f195) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10e1d1)) (.fork (leaf 0x1e61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232462889)) (.fork (leaf 0x105169) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4b81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d44a835) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19631461883)) (.fork (leaf 0xee19c31847) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844e891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2781f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da3a472865)) (.fork (leaf 0x1a22c448889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3983b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d439865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x10f1ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f62ec598ab)) (.fork (leaf 0xd619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c828))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x5602c)) (.fork (leaf 0x1101a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63dc79873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1942a845)) (.fork (leaf 0x16a2cc52835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1dc34867) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b42682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844e899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10218428821) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744681d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x2022043f879) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1762dc59833) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14227c4e89b)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d236464889)) (.fork (leaf 0xf61b43582b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15623445883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x106151) (leaf 0xde1ac33863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xee19c23827) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x14224447889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14224446889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x16629451883) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca31461845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1161b1) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1141dd)) (.fork (leaf 0x15623c45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c32863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc31833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x107145) (leaf 0x85)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f18d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d44c839)) (.fork (leaf 0x10815f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d2394628a5)) (.fork (leaf 0x16625449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c436831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1121ef)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x104a07) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d432845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10d197) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1cc32855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12222408809)) (.fork (leaf 0x1da2c4568ab) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x19a32c4684d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc53897) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c53867)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104147) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232462889)) (.fork (leaf 0x102169) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0x11a804))) (.fork (.fork (leaf 0x107131) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a228448889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437851) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35462895)) (.fork (leaf 0xf21d439835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11620c05803)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2444688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x108153) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2cc53897) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x4f01e)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19426845)) (.fork (leaf 0x17a2d459835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8a1)) (.fork (leaf 0xee1a433827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xba1540e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3344684d)) (.fork (leaf 0xda1942682d) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x112a23)) (.fork (leaf 0x1c22844f821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc5a8b3)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842c851) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61dc3a873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63746d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x116a2b)) (.fork (leaf 0x19a2744680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee35c5b897)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7506a)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3182b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623445883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33847) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43b859) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1d239c728e3)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0x1a224446889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f47d8f5)) (.fork (leaf 0x16629c51883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1941a825)) (.fork (leaf 0x16e2d4598a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xce19431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c64851)) (.fork (leaf 0xf61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1161b3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xde13c1780f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c48821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x11318d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1021842f851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16625c49883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c428831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c32829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13225c4a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45582d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b435865) (leaf 0x12789e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17e2dc4f897)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de39c718a7)) (.fork (leaf 0x115195) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1101d1)) (.fork (leaf 0x1e61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x72064)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d232462889)) (.fork (leaf 0x10a169) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239464869)) (.fork (leaf 0x1762744d893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x106a0b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227448821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639471863)) (.fork (leaf 0x11018f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c436869) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x10e1c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1b432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1d439855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x14620c11803)) (.fork (leaf 0x1622b4558a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b633c6584b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234467851)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x5702e)) (.fork (leaf 0x1111a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1541a815)) (.fork (leaf 0x1822c4568a9) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de344678cb)) (.fork (leaf 0x1da1b42682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1c22844e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2644a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0xf61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f636c6589b)) (.fork (leaf 0x20220430841) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120810))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3446684d)) (.fork (leaf 0x1da1b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec4f89b)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3646a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3184b) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19623445883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x107151) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc598a7) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1101a1) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1111e3)) (.fork (leaf 0x16224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e02b8b2e84d3030406180e084cb110c22080e084c72cd44ac8bf112b5029e59586c9014e1b12130c9551669097e50c8b36819b25c4066896684bb09dc137404784ce09b4023825b84f20392129c08f01d109467a78a611ea109365f089a08497095c5b4825a8493137c59d42479b820a1c6e142458ef21dd45a442418eee1df45a4423d918e038a0eccf951f2e07645628b34847726344c380ea83732cbc0dc850303cf2e240f342399aee363211bcdc104fa370a11ac97117b225aa119cb3b086908c64ae8b34845f0a9c599422d949e2fd452942238e2a1c3210ecb3b17761332082cf7f020a3e02066c0a90199086646189a0842f3d3c7a88a6b14da03aa08acb2b05be0452105c115165508264e781ba813b02743268b2a84073aac76041ff9e2a040c78b41fd9f4207f20e9c1d31f5507f60e98fa883f3296c52c8b4883ef294459c41eb8e3603aa0efc559042614fa0eecb2f0a0206da0edcf4f09323d420eccf950ac63e5a0ebc9891691074e7d281071f4d073e0f58b2e839b246c48e8b48819b033407541c79b820a046e141c5854a2cca0adc15b0e422cda04ec09d166105b6597816d09f204ca0d4c3530351070e598816304e106ee4b78bf712d906e654681b783ca2cba0dac90f17ea244a0d9c571166106c657d81b0835f25dc0d741b19356268c5a441af92f603aa0d4c35101c1069604d8266832710d459c8429088a2cdc5678192833f046408d80e48327221c52e8a1a831f0f141e180e0831b0e7c1d280e483173f0c7e9413b827638920c3c13b1c45060e09d8e20830304ec70f417f8276387207cc0f91a7105f607c8d3682f703e469a417981f234ca0bbc0f91a61044e0898d2a82eb044c69441738226349a0b8c1131a4905be0898d22824b0494686416b824a342a0b3c1251a1105960928d0682c30494682415f827232920aec1391945055e09c8ca082ab04e464f4151824e320a097c12f18e5053e0978c708007000c632413d8006318a091cc55027a048c6234149827a310a0a3cb270be5051659185de82870c6c4458b3682831b8c3728b48827f2cdc4428a5d143904ee70c80011c3504ce0f08b2e8257021403d4129965a1dac3b488eb06fa010459441259a0203ec68141139a3e3484088cb2f02de2cc2087cd0f170a3442086cd3b1a7a03f60cf8b2e81f334b40808d2e80e7335407c8cd68017002c6738cd519ae03f400581350272339c0398c95194a32dc0058ce9199a330207ecca916fa32aa039ccd719aa322c5b98c8c801704fc0398139194e04d464c8133191204bc63c80fd021e04440898125021a002c7e88fcf1811002e0058c16821b04346124125825230ba089c125187904460898c4c821f043c62e40fd825631aa039c139026a049c0978003197632f46548cab194a325464b8c8b191a32146398c6501fa048c0888c45188e310461a8073186503f662a8c4f18a203f409d413f99a2330209ec13d186203c4619413d822230d209dc6b9165504e664d80ff193904d60938133190d049e09a8139024e048c0888c5718b231446228c47188230d40388c328273000c6334135825e31d2099c133000604ac6344133825e31da001cc5f00063182097cc6d01ee31ba095c10f024e316a087c113021e312a089c125022630ea092c129024a30b2094c12902563f3c7e68c068257002c60a4129821a308a093c10f02463122087c113021e30e2089c125022630aa092c125024e3f347e58c04824f002c6094125821a3082091c10f022230da087c113021e30a2089c11302463f2c7e48c028247002c6084113821a307a088c10f184e04440898fc71f8a2ffa089c00b181904460868c1a821f043c0888fc91f8e3002088c00b181d043e60e810d964a3062005cb21181500260048bc9001504260048bc70015041e0048bc5001504160048bc30015040e0048bb70015001e0048ba7001500160028b59000d04060028b57000d03fe0028b55000d000e0028b53000d00060008b51000503ee0008b4f000503de0008b4d000503c60008b4b000503ae5938b23168903965928b211685038e5918b27168103865908b25167d037e0058b1b00110376589800a81b72bb400540d99546002a06bca99001503564f3800a81a7278400540cf93be002a066c8bd000d032e45d8006819322cc00340c790e2002a062c73f000d02d63808002816719a400340b18cce001a057c663000d02b633080068157197c00340a98cba001a053c659000d029632b80068147183400340a18c16001a04fc609000d024e30280068103180c003407f8bfe001a03cc5fd000d01de2fd800680eb170c00140738b76000a038c5b9000501be00385b7000901b600385b5000901ae00385b3000901a600385af0009019e00385ad0009019600185a50001018e00185a30001018600185a10001017e285800880bb0d0c002405b867e001202cc33d0009014617e8000809705f4002404782ea0012022c1730009010e05a8004807b02c40024033815e0012016c0ab000900ae053800480530294002402780ca0012012c0610009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3a1474d43419d0e3a6a19fce871d390cf60c08e70827737a409d433b9bd604ea19ccdbd1ba50cde6df8dd482fb36546d3400b801636120bac00b1b05000e0ba8003196105d66568cc680133eb4004416b9f5a3ec2091c1231ad9053e0918d6a8017048c0058d6e825f053c6a94123866e05ac0be8175025e048c68d4337829e355a157c14f1aa900267d7800883a73e8c0e941d99f220762152cf8d055d04167b4810485473d9c08241959eca0652140cf630329061e783818683073c140c141ff9e0607fc1408f0e83ff07fc78d41819c6a06020bdce3302f505e67188178854338b40b9429f82ba0a841518e2b053e38ea151c2a31c910a861508e56827737ec09d41719bf205c20b2cdf702c905fe6f9815482bb0cd40bf82a51be2057470042a5854a383a19acddb06673714198cdaf065f3664153cd8b049335d40bbcd6102df04346a6416199e20522086c1e5021a05dc0b78d1319de0582086c10d1a7d079666c818b995a330a09ecc410279057e61f813c8013062c004815f1f7100260048fc08317062c0f2815f1f6d07960048fbe820b04147be82491ee504160828f86832b06547bd82491ee106560828f84830f061c1408f12830f07fc78f418383060a04788418383fe3c720c0c18103060a7c7214183854639420c0c2a11cbd05ee0bd8181053e39020c0c2a31c9d05ee1508e5c82f305e40bd829f1c7d05ee1518e4c82f30a8472d417382e605e414f8e3c82f30a8c72541738542396209dc13b02e605747044173854a385a0b8c18702e205747034171854a38520b2c18302ca05747024165854a384a0aac18102aa05747014155854a38420a7c14f02f604bc68b8172829f04346a14149829205e40b881651a2905260868d40827b05540f28195029e04f40a482a6865b0104594432b88762ce421789f1166d0ca67ba81511eed0c9e77f8efd064e3bf42038efe864f26bc59a427f8ade15c413f8b38808f011c59843258002232c450887a864703dc05c809b00f5088e07d822284bb2cc40b1825c838310d459e41bf965a06fc5c181c0816f03fc05b4007800e21ca190c76b16590c7e1f18b34863b000443d431b94362cda18bca4d16710c5652a8b388627293c59c4107820e2bca187c005117d0c2e5258b388613294c59c41098212165a076c0ed16510c1e4ac8b348207040c4f4430587c22cd2181c3e516690c061f38b3485ff0fac59a42fd87d22cd217dc1010e850be607b807a81d303a459440ef81de2ca2017c0f1005d078e0f18b2e85ef070459642f5899a2cea179c0fb0e1909ae1358b3084db09b459842f1800e0bd2137c26f16610bbe50e8b3685db287c59b42eb8ece2cb2174c76116590b9e3b48b2c85cb1d8c59642e394422cda16eca17166d042e0858b2a855b0ab459942d98d962caa169c0f70c310b3e3678b2a859b1b1459542c78d9a2caa155c6c71655059e41a8b3282af1b24595412f82ce055c67a8cf719da33ac6608b2902422cac66a8cdb198a04bc65486911955055e0ab8cd505562ca46608cc5025e32a405f8caa857f3b6411d8eda837b06f459642bb86aa0d5c07042b5965e06640b4813285672cbc0b181ed039d0a9e1538c5282af055c66f41d983b23e6a157c1d91f310aae0ab8ce0832b065463f41e583ca323a154ce89074e3a2a0f4ced912fa3b6a02cc37f00b20e020aecdff024a37f20adcdd11b6a36b20acce8912423a2a073cb2901d22dd40734151951a13ec59c4139870e2d741c1405780ae17c4595413583d22cba093c97912ea2d22092c125024e0b9c597412790ba2caa092cb3305b22cc2089cb33057a08ba087c191045d03e6039824a81eb0fdc4be8b3481a303c42e3407382b2056c596400b821e0aa407c811302463474092815d02a2002c0938135027233f46758cff195233040398ca919d631ec0688b2880e7320c64b8073195632a46768ceb1916323407a86b3165501ce6528c93194632e4666807319c505460a88cb3198233220aeccc102ba3334672800b19fd0aa60868d46821f356c6ac82a91a92043c6a542a9824634640ba817d02d704346a2412382d60aa40ab8ce50246057466742a999f6055c66f8cd519ae33e46768b8119d5055e0918cc9198104be0018cae8247000c0a88cb48007055c15482ab025e000c15381228557065464042a983ca3242153c2a71656313c2f88c50854f313c02b8c50854b382c0038e0c854739140028e468543394c4678e5485033c2c4e88f0884930a041248b371ed62a1c7b64281965a3dac2778f6c84933dac1248f6c83b307647cb82811f29076659b81d91f2e0a347ca41d983b22cf20afcfb302123ed2004cfbb00123ef20aec1511972057c0f28135192905460ae82a1032a0542150c1e51925065663d8b29012231f2086cd3b032a34ec0868b330e9234f20cacb2d1a7a065459d429f9c6e229c71c426784ce2cc20f2cc8b013a32320f0ce831d2e3a647448e8b1cfa2ecc73a4045965e078402281e4853b03ac07f80e4853726e44db8b488197248c49480ea81932cdc06580c914350a66088809d04cd0a5e59b8a1d17e2287a149cb2b015202c4363428f87720ebc072427184e22cc2146c55705170a0459b42898a7e2cf2143cb2d0322138c0df42858eca2cb207ec0fd0e922cca140cac10ab62cf2107c20f0422038213fc8a512e1)) (q (ReplayFast.packedGroup 6 0xa7e0bf829e88db163c59d446b9dea060a231c463166d11a632381ba88cf014c017446589da0422231c3970e3a0c6a217c71705e50ff659c8a5d113a0c4a05fc0bf16510abe157836280570ff40f48b34805300a4015825883ff10bc77881fe84d7008400c8b3104b6026413544619ae209046b9404384d62cc201ec03300860962016c02d007a0962062c0c501d51026010801f0032096c20443fd9db20ff476d445f8042007c1fa8b2887673a2c1d98e8888bb3a245d98e8a847b232411e444b965e0674225445b8b1a2c0459944599656274c166412182422ca2076c0ed1651115e6da8dca82c32ca4660816087db066c1f6424793a62caa0e3c247038e2d1a204c19f0811096e13b825a88ab069c0068353006a0384134802e81df37040778dc287070e0c5d4838088a702e405d80e088a310045a3444f9dca3d5c77a8f47030611360cd8f3688971404099444997520c02223c6950d26038a222c9cb12cd10fe59a82ff16d60c0a21ec43d166d02460488b2888772cb4271843a887b0c6c5f182e2887700fc0de414b829609dc125405d80b6017409c443991460c720a6c14d0586095221bc405079910ce0a18881063d109e46383a887bf0b7c09940bf817e1a4459543879cea3a4c74a81591cc20cca103c68707bd08166b88d73040a081c072411f86220e1a08ec11d023e2d1a1f4ca87069a0bd21c6cb3d088609940c7838c82c3000c0b0841d19a90eee34487470bde0eea1aec37d175e0e12194c559063d076e08080ea82bf0ca40af81da86532cdc0af8f4906d6109c1f4412f8652357c5978b2d1a9610440978d671af50c9e0af83e8855f0c9c1ae41ff864e07fa0bfc329055d05561f7817e827b0ca41f7813d02aa39fa0bcc3ef02f10896194813d044a378a0bdc3ef02f50cf61f7833c829f0ca40a74431865204ba060c13d06520302091c329024505de194813d02ed05ce09e832902e50926194813d0491107e09e8329044a37720b7c329027a05ba095c329027a04aa0b0c329027a0582001c329027a000a0bec00b02f90a8e0af82a2820b057c082419582be0652140c15f05010d9620f836486c7107c1b14183864e060a0c3c3271df6061a217c41f1e4d066e20f8f28832f065c0cd80e0885b08dc6e740ef9026203c07540ed81de2d6c0764285965a0c845f1828483c7078c5cb81ce853b3a2414e8e8a80770e9401d838488572ccc0ce82d50559109e7ab8f5904a23d047a24425827a0ca46af816e88470cd44d042538bd2172c068422d965200fc202825282eb35c420887771659012659c822d114a07e4545830a80170ca40ba84231aba1084024800a8847053c00544218822352220fcb3b06563c8a194cd0f00e634420afc329167504f609e832d02bd0126097812280630124018802e883b33b40908cea85270b6403c82cc815702ac149441b812e0be20e2cb3305aa07120edcf4906d60fa47ab8f5903b63cfc7a240ab8156029415544199ae208046b943779abe0572001ccc10005022e0458376882f39a473e44159ae21dcc6b944139e9e29e47a844119ae207d46b9440d965a1c643b982e6860f05ac00440ad816602b41834231846202bc1304409813202da203c9710152259a1fcc70f05e50a4e149830687eb33b46758131026e03921f8ced11dc90be603e82f887df389c0a18e28838b06740e2409385ca024c17343ed9e6e0fae7a38f5681eb03d407243e985460a040e982a502d607f400443e79b3e36d21f2c77b05d10f8e1fb896e87c318ac4af42cf859e2f640ab43df8c8e0b4a145c56505150f66497892b16910f5e59b84e3165a1c7c54382ec8633054417a414382860c6459a43d182a21404485432591060c92040cb3705da0e5c040809f05d10f36271803f06fd09ae1358b8904d90f2e0f6829c851b2af459e828d04260a221e4cb37169207e453e82ee878f214c42d81f88783029c0ab80a1072d08b61168b38877f0b5415843bd8e8e1d1407143bb8b9e03421dcc74504450ede4f689ef01c50ea643f831c872706740c48b2d107a03f40b3402793da0e4a012c025004e03ba1cbca5d14be03aa0f3cb2f03ce06da1c9c8810649094e59482c304a50b8616882e1168d0e3659e855904420a221c5cb350ab2021c18f41df83be2cf2114c22b045203821c4cb290586020c074437b887e10f4070437783da07c4072437585aa0af40c282b086e32cb4161814d03790dbe01a81a1005d0db634282d2866b26bc2038b348667399473c42a19cca39fa0bfc17f05410cc66e38ddc865f371c6f1417782ee36c2153cd9b1b6105be0b78d8c818303046b4429f9a9e35a20b9c0c11ac505766a78d6282ab0a7c0aa817302ba38ba14fc29f1ccd05561248155066a37d2124c2250666377a112c22506623722112c177065e36ca0bbc177054e36720bbc16f0492363a0b7c12b02ee35e2095c0c102de3592086c0f70026063c09540c182c204346a8407b81ee0304042822500f50a761dc892712620ebc14e41e5952a179a0eccb050dfd062e58285f682932c1449b40038006336c0a481e519e50586001816103163372082c10503b10a8e15181d886d73d347ae43699e9a3d6a1b3cf4b1eb50d967958f3c86c73cac79d435d9df2061a1adced71dd50d5676a8eea86973b5c77443499daa3ba21a3ceab1d850d167568ec08687) (ReplayFast.packedGroup 6 0xec674083ab9d2e12c20c3c4dd096611fc19980ef0945060e0c181868537272c23e41038536040a0c0c3c707620eaa05bc18f07fd022e59a84050115004e0098015016d003e008800f08a905ee0c0817a827704ec0bd433d83020cf20e9c13b067905ae0e9816a868f12b41a34513895a3afa258c4ad1d79053e0a784b08247048c25841719bce05c2257cd7d095d14462888b3085af089c16b450788522cf2231c06b08c50c261848b38877723141dd43318a0e2cc218bc3171661055619881548a2336b4216831709ab37946f0817109a9143e041832289df33b467584ef07e902d659c8309016a0a5a286cb3914be1c8c184450b9dca3b1476844d396720c2418a8ae7053112160c28484883f107c0aa43ff9d8a134a11fcb31042608fc13743db880615641ed83ff078e095a183c307061d14266e5832e8a0f36b418b43ab8756096a282cec51d990c3e0d78397061e03aa112c0eb000a096a0b2c22502c9140e1cb831489933b9426444fd824e25ca156cb33056e086c15644fb86923b441578ee508d60fae79f8b39166e3cb412883ea82bf3b34772815e89ef26bc2028262898701ac261433182ee08dc19844f5831a0e12187c89d110e0c3a097c12f095d12ce74a84b289b733b467584db07e902ae055899b014d081610284ea89e30b6c15844eb89d60552277c00503dd13b659c8a5d11360c520a3c057028d13ae267833089d33a24745847f060d135e6a58b2d165e357c20884d682272ccc1348112870f12cc22e838689cf37940b844df9af612ba08fc39f023d137674984b289b704040f7439582820e5a1c7c38f072a04e21d5c3ab078d135e0ae823889ab11d40b2829489a73abc14a415f88d63b840af44c988d60faa12cce97069212b41578ebd06ce3b44264425784ae2e0c12c41ff847236820afc1ff02bd13462638294899f08e415344cd9cd639f2265ce9309663ae2264c44f0595131e6f08164849309240aa43eb86ce11341f582ca8593013c05d810c807b00f407185ef01a1062e0c585e282130b242058108898b038c1b6c64706d9130e03381af0c8208220cacec503d2065225ec09901c912de44d8927121912d644e8234894b2b545a44195869206541578366892f2ccc106842a832b39d473581e11cfa12b41c38ebd032909c613a8270884b2cdc44384a4852337041488dc2832b3b442598ee51d7206521a2c0ff01d50c9e4888bd112290c1e49380ea854b272c4d041959d9a11ac770844d03fe3d1c7998f571e8a04147a981d3032a0c1c0fec2a503f90a5674f82950689057e14a815e842b085424b842485970a54193413d842a125c165813c844b125c10a8224868f3a7c1a342039d3e080a060c497018105de24b821502ed05ce24b81728493125c10a8248883f125c10a841e82df125c10a816e8257125c0954003892e000a11cc215047105f610a817c801708540058d951b51074e14a81d283fb0a540fe44b39d3e3a9a258c2151b2512be10a8d90895b3a7c754432f865e0592255c45d1ce90a5614a8b391f3a2b9c7cf42959f3a11cc7cf415b9b76056a148c2950522039210acd87042a3622216cb311b5a36e42164215842a2cc2254c44d1e8d129e46588cd01c5129659b8a5d05c5128e198815489432cdc52e843c850737041418dc2893f365c11b8d9f08ad0b5e16b8191057a02f42c582b0893b125c5958cd7083a04aa24dc4e505e90c7618e80e28933096c138416182c2125e6548cab017d0c5e6d08db5062d125623a8e80892737644178dd689231e343c780e2891f2cec2c5848e859b26744cf82cc891f0644246c4e305e9122e0ce8364891306bc4b1896505250c260fb8bf70611043e59982b71666086c087436b9d120a3c745433b82ca372c6f042ff9d12076c7454033863e00cc17f4165859605920aac2cb02a905c6165817083030b2c19d413b859604ea0afcf3f167206047a3815f06d63ccc1938f2f04a23d5a045c2ff06020c44045402d8a92153c01644879666162c0e24485856e0d921f6c50104390d167348e8303c20cfc75483451d7a0d2476882af1dca0d9c23583ed064d0cae1958b3a8907139426d8296838b2ccc2158b77038912066b8877b1ae511fe74489311d150c5e11b8dca818b024c06282e6814b25ec052896e82131544084430b96720c2c5fd831688fb26a4461824c88f70cd44d483cc88f300140754451824e040a204c64705990fbe04484088797272c10c43c784f609d45a343bf88161142165cdef059637b2091c1231abe359a16ecb370e3e22240f9c2dd17f6097a0f7c6e10dce03aa05bc453001900f6342868901c500b60f981ef168d00a6016803d005202da1b2c20d077d08be59982b904d208ba0ebc98103ad09560478254866f0cdc6dc8dac85ef0ae410d82b081b7097c06d82ee80e71c7c59680730e3a0f2c17b436396560f1c1e0419b966e07e45a48ac90635061e0c3819a82f3061c1b1416582ca05e20a7c14f1afd048e0918d808337066c1b2418183363ce20bdc17b07de0604739447782f639ba23ac17b1cd9060e77b818288e715d459842cb85962ca2231c06908c50f5e3128206864b27b4192436f89b60f5a1b6c78f0c4a0db2086c35306dd0036006810c83b7249c147893103b5078e0f18b2e88e31e34389874505e511be3c786390c3a0db20bac1751ae5))) (q (q (ReplayFast.packedGroup 6 0x15b42b48b4705c20b04138812d03920bc2112c25f0125081e0ce820681f3084c59b832b036607ac1cb852117e22b3c14b80c5044a03e20d7cb2b0986273c59b8be115f62bdc4448a83013e03140d7420784d20b5417b41af88d2191c0d78207052502f659b80bd158e0b6a15ac62b0f79097e12f8881077908fe16f82b4813f2cdc4d48889047e09344f7809e851b33b43748cea84132cac149820910a6049a0d9cb37072e07ac14b828d0e3606cc0d784b501d50b7656782dc80a336b45988431024620f46cb816100a107ae59b839705da10940f5431795fa2cf216ecb3715060b72175c157014e0912014c25b00520392155c2c717be0aaa168c1fb01c9001e0038afd167909c6168827085b72cdc21e8a5b01790ab6072818d009a0e72139cbe1072505b616f816c84a703f410e41038342040a123c1110265001e214834d1602001a06dc16304e5001e0038b2b1dda335c001817f0246002c594841d1982030411a8da5066e028c6eb81e91d8a036c1ea8eaf1e5a2cdc57e8f8b0a0210d459c8f3f04a20a6c7308f5f0486074c6a482150a2108d60e381f78842137a0d2cf5f050105060fd81e281b7001c5958b2905920994110850f1661001e0038b28818b2cdc38d8a5f05dd022675784d08053022401440bd966e0f245408b3707922b2c12f40b58c8e259a003c43508522f04195834d000e049457e8501166236b411b821305be0b5466a8dd7000605fc091800b0672090c6a481c71b4a10b4273817b19aa000c0bf81231a92071c6d2842d09ce3d7c57d8af71b5a2cc44e781e91672130c7628b3704a23cb479f8eed1f16050c23e88a51cc211d405a8b39166e009c57d8af7139e1a3446688ff11e6240422c81570c8e091425380c5087a143453e8ac702820c3a05ac24d046a33047578511052a08542638ced093e0914567843c80a3071c6d1842d093e1352003c34d08522cdc21a8b3917820cac0a185010986273c12180db044203dc2808bc104863524218812300163d7c57d8af703d210d459c84c31d8a014422180bd1bae10a459b82511e5a3cfc1958eed0d1a2bf47c58143166236b411b8339000e26644d489a3087239841de81d302c222940e382351b4a10b475784e708ea0a54263849f107a2b3c38f8463032610f407581f904a6214c2488166800f2cc411080f715f62bdc4e784351672130c2148b3706561a340a1824d114a23fc4798901094e143418780b5048a069441c88530eea055c003809b0a1e09f42948042834b296422881f8816b2cc418a81f7016a06cc08881a4816b2cdc05a843d09a629f45638141058d036e13280f103420b241f482f5114a091c4e78b370d1a11a4323820712ce0a4c244839701b5091e57d8af7166e1a3401380c481b71c6c24140c5966e0ef4071871505de29741cb8245018a17b440d8156813f2cdc541823f11a61d1438a80db052e0b9417583971072027a11ac3dd07aa24fc14481b30469081e4ba8afb15ee2cdc429882503f2081c4a2843c848b296452d839484870624246423f935208f44d0422b9b3e081622b84c68213138408441c7853e0ddc25740bd833a071a051c58b017a028a0e8c72307f1040e0cc80e08147067416d82f6813f1de4122809f0146049c08141719b9605c20c5c4750761051e0c58146838f09a417b415182a22cea0decb29198212720cace97068d06460ac8e6082d70d9c75c82cb1da6113a01bc037166e10a20b2cdad02c9044e05e8454821f11dc74040bf84560c8a05bc97b07c102460fc8b4914f60bba01bcb2d08b62cec01b89a911860a6c08780b7017e024205bcb330322043c5bd82ac8123091c4d0405f8d2a1a4c22383b7110210e201bcb3b097e2cb4594805f006e2cec23d89cb049901e638882f280bf2cb459d8b330322138c22d810f165200fc1b88269088100de01b8afd006e14d459d84c10886110422d805f165900260b5800880bf044c59440379f162cec01b88cf1ebe2cb42718e6108b62cc45948cc1079a10dc09c8eed071e39d45fc8d4b02c20a7c02f8eaf0802102c596803f177a2ce412884291e5a3cfc260832b09c605442188123001622946d68b2f1abe135c20884ff09be071c6d2842d062e0ce419e817108ea3a0419f8203032a2ce445281e917f209442148f2d1e7e110c19580910c561894253850d060e24c448685ed00f22cac66b8ced059205dc132832f045602dc191419589ee25ec0de8931121a17b403c8b2b19ae33b416b81771bae0cbc2518194837b2ce41cb83150366084c0df81d103aa09bc11f8243037900de23f8afd167610a42218441065612b44678f5f02a2116c59884f11cea12146eb8b2f09e613fc7768dad16622cb42088d4b0862357c6b384df093e131c73081231b2e368c6dc82371b9e139c23a800b066e0cf4740833f04262ce445281e91f16094427184f91d5e0f6c1bf8161006e05741c682050366297c18a44f99a9610c40918da31b5a36e459882371b9e139c23a800b066e0cf47968f3f1d8a0a52102c2371f163cb46cb84af093e131c73481e11cfa0d1c7628349055e0fac2358ee51da2144c26e84b31d123a2c2748333075e03fc1024485965a2cbc2428269165113c659d8501165d12b659d84f9165d11fe59d8b2d08b62ccc15b8b31092e2cba0f7cced03de33aa22ac2bd030a13c21ffc00302b9) (ReplayFast.packedGroup 6 0xd9459743b1800605fa1b2c19d0572162c1348364875b375c0e983a885972cc46d6823705950ea66d68b31001608dc19c43a78016369419b40c19656335c20e80c0843f053c6cb800b1b460cda0dbc4dd06660a7400f8154835733b43758cea833f2344471824c82a706ac070414d811e156410f814c807306dc161815301ca067c01c43a5966e10bc38b8a2d05d90e8e4e7824c8743010401f82e4873f10d459e439d97c2059a1c3c38709b90e5657e8aff092e2cea199c4dd096612ac19940f381e62cd210cc9d304310e3e1ec81cd07050e2e05f8264870b0014107818f1669098e596806500c22a0c2e78262824333b4675812084fb09f459841c19ebe2cec59e8f8b03820fac2144377967a10d459d4105889a0412130cb3504c200da079c405035500e601c80f284c3050c1304369885a139a1a2cb3b05d62f021a0c49b1675091e12380f483c3078476c433f914a111219ecb35078a0e2a198c33f068212ac740415d82c2057212cc47506863a041018258865f2cdc4428a5d05b90cb66b384de85bb0b7459b41f383e62cda0c3c2a1030d0c3e44a887d06390b2e6dc8dce830f0b2c0c3429389020a4a186c30d07990bae59d8501069a090a16cc2eb165509de2f6827681632cac32082d9016225a2181c55f08c90b8e0a180c480f31c8c03c426996760b8c220844304d22ca217cc1f50ee62cb211ec0e3047a071a178ced907e63b6a177c0570222112a171cafd167905b61cf816c83572cd4047855903550b8676c802b057e0f3c08084f485bb0b8c5f282ee85b72bf459e42d385da2b245a442cf859e2caa11cc239085d07860f08eda85a3236c46c82e482af027422c40a7814e055c05080ea859712ac26e426b9cfa13741358e8a85830d341f642ab965a138c0f681be820b3d1c1b4810482db0c441c240d79216035c489404f965e0684027816c827304e4594429596561a344e980a6832f030c01a8196839f2cbc09a8b67039d0a4e20a834502110a06071889f063909ee27984ff168d09de48f81b484e33d7c12f83ea80b3138c01f805884db172c2f580d083d73ae4769835b055e0d9c0f582ca835b242c48b80d1074e06b2135c4dd030e249c74441af824e07840d74263965a0ef4172425f967610d212ecb3b04860014596425b8c3a18e4169416f88e62b9c59c406b80da01ac20e81ef165502a605880a90495053e0a78d71024610c46a58d49173635ca0a2cb35165210144df4091965201040a2401581222cda009c015002505060b78140832f00440cb416d82da2cba0b1c163165d042e4f6810a838f27b40e3425588862cea04fc09f165d090e1218b3a817f0f1405f409581720252125c2ab16550846108850e81eb03d476c401d803a0064084401f8046007c08440ed88de038a03ecb29023201f407641ab83562cd2123c101057d03d676d802b01e906b6196838083570c3418f40e9835a06ac074423f89c60e0a11cc111026508d624c8b30844b2bf459e420f9676110a104cb3b085102fe04280be840f2c04599408d811a095a0f5cf571e8e113423585051dcd07864c1898b1691071e43f84388387023c59440db84ee036a0c0c27704f206041d683b501c906de161825482c707b40b18134812b025417c404d965e0624280804c80530b0c12d802902a6092a0d9cb2f0a02015411f4197832e119a0d7cb3508920c0a0c6c17f165e357c6b38234828305840bf8d6709be0cc2082cf570502041208eccc102a9046e27982f480272cc4107825b0025045e6d6841e822b2cac66b841d02e5041608281fd16020022085c8a1075104266b88d73165e1064168404d83e201340f340f985ba2cda05dc40d036d02960928246805f02ec017409f82c60502044cb37110e1282028c2030691011e2c2810880772cc4109856904f609b2009c097008500161a68004800f105424080ea800b2ca404f8e61166208dc6d685011602090c6a484310246002c19c81e91d8a022416f805515fa2cf41098435167210a459b82511e7e110c220832b1ebe3e2c77680070212081c16484531bae09940e980f70136020c05f80130a523abc135825d0086063413d813909ca136407c80050076046c20080a5022d00160238051000a03ac261810b022a103c08e40519e5a35240288431024636b45988b37035e12046a4843109be357c6b341af9b4a10b42738475052a131c24f871f159e0892052c40f078d027e59489a90a022c041218b3101122bf459e821308522cdc21a8b3917c22bec57b82c904ca03dc04d80131396229404f80a512f6098a096c83d0e3e0b9a07ccb370e36297c14b408996523354001817f0246140458082431a92071c6d2842d166208dc6d6800b06720cac57e8b3d085210d459c81af1cc20cf459584c3139e084c59b844308823d7c7c58be115f62bdc77680070212081c6eb84e708ea02242728a7d07d204e408183a307420e941d3839f04b604b40c68101061e082404e8043038615a4170408985520d0473081e91d8a33540018d49038e2cac11b8b371e7e2ce4195808901f220f438f8acf06da089207cc48119aa000c0e38f2d1b2e127c2638e6903c20d1c1a482af07d611ac7728ed10a26137415084a3054e08e46af815c811339840f48ec5166e0944796832b036607ac07c8acf0076127c1e98088825b2cc410980970086)) (q (ReplayFast.packedGroup 6 0x3ac45948b3115fa10a41ba8dd702fe10446af8d6709be0ee419884e71d8a3bb47c580e91cc20a0410180f5114a1a3404540b3965602fc164826481630d647444059802a2cd4594840516622cec0578afd08520dd46eb868d0312138c01f80e91cc210dc02c823f06323bb459d84431e5a3e2c17588a5082233040bf8d5f1ace137c1dc8f3f1cea3d7c1288eb1166a2ca4762833109ce0a04101808b031e0f3c1648ed919aa082c1a48e8b055e249c13884db08d605cc772829905823b42045cbd1166a2ca405882c90116077a058cbd1166a2ca413280bf01160e32057cb39077101c603881470121005659d829b165200545958b31166a02fc1648264802b02c4596871f107a10f459a8b311506100402b801516722bec3468b2d0e3e20f413180f909222294541840115fa242419584290882110c19780af076a06840818393025a063c07b812510a61aec57b81df071610bc0f1816f048102be59c8b2d107a2a0c38f82630802272c45280f9092224241958429065e140457d868d00ae079c08680c501d602bc56a83cb08de26c44d2819e815f02d418583bd014a0e7200ac2db16722bec3468b35165a1c7c41e826301f222944e588c316520cac2208015078a0f2c4d889a5015e2cb4541832f0e3e0314075840708de2b540cf40af91ba040c0dc8326802b2a0c195832f09222cd457e871f107a077c0b7851d016a0f541de81d101d619044b5898d1302262405780b3087e1ef40a183a7159a0054429839c848303ac3be840a833f0ef4120812c818b2cb441e82f9018a067c174410d965a1c7c41e826309221a34541840105aa0bbc15a80e31062096c20680ea81632ca45988b3500ae110422180b1087a2ce422389cb114a230c17b868d1396230c46e89a081632cac05f8453021a0992045c32b167205bc294851d06d20c2c1cb8641016225ac092898d0116078a223cb2908862cd4202824303520d7c19e437584d20dd2222c0a5016110f659d8434875b2cb46a484150759061e251818688770ccc75c43db9ace0d3a1c5cb3914be1c7428683150612038c21c80f10451078e02b811103c5085e79f8b39057e085c26442f782a2140448a41f580ae07d40f342b1844e062a14ccdad07b62cc2141c1bb04fe0a6212ec197084207fa12cc3b10662109c2088d49032e0a0a105c33105ee139c12c41f184ba2cea0f6c2c90715062e16a8269056103d679681891cc2015c0dc818b03da07c476880f506b63b94157820a85170a2c1764439966e05bc516839505d910be185816f0719109e0ff8282870f107c1c340dd81ba1292212ca5905b9107e6da83d888333ac41d5440f89ba0af2205c1d712d5062e47a890903150fee20582be87db043c1f643b39db20fec76d42c19cd20b02019c5ef098900b659a8e8907660dac1ac802d00650f6e0ff83da838308dc7588f8b1ebe36b419884e70502080c24a83ab1da207ac1ad84dd055e39f40e08e6908d60cec7728db51db600ac0ff83f70211081659c88a51e5a39d47c58eb11dda39847628b311b5a0cc42738281092a080c0ef836914be0afc10284fa88171dc40f0440180fe01dc174425d8a0209721c3ceb11cd239f416081eb070e06dc20a815485830a1c16043f389ba07ae75881ea87732cec21a418b9d1639d40c542b593de0ee2105c3f304e1046659580990232082a056cb35015a0ad20c1cec503d23b347728ee10305057e59a8eaf03d23ae40af43f9966236b411b84ea87e73bb423543ed85520eaa1f0c23704550f6e6da83d9846e0cea082ced106963b94157846b02090ca64298b31017e2caa047c08f06510b6e21482da826f04dc594424f9cd2093a1eac0e31146109a1e9c0bf01c10f2673582a0878f2cc425e8234876b068c59741a7832a069c15343ad87fe133a046c27901190b061d582c1034f12ac73e410b82160382018c1a7006107ce59b871f159a2a040f9416182c212bc6af815c872b0a2c55f828886d305bc2b78314869f137c2108002842b133c2108214868f050c0f9412d825a2cb2198c21908590c7e0838989130a03aa141cb311b5a08dc6da8170840b39841d582c1053a39f400f82831cd207fc1024003800612bc6af83fe861f05f41b442f78016086419b842d076908e64f7823885833a6425842bd9d32144a153ce99068d0a7e23b8330850f11dc741428188ea0cc2127c4751d05053e0a78da2845b053c6d241238246368a10cc1231b49002e091800a842b08541534197842a36820b0c161053d05fe0b0817e8007000c14f418d861e038a0b2c4a70501004e00c8012828305040b2413b85822cea085c34f032d01e64f78078816b273c05a40f99182042a074c0e91abe053a074c0f901d2375c09d40f982c20632074c269165e2cec1ca8b3d085203a407c8b2b165a208c41888330752398459b871f075a08620eac373063d03e659d839501462cf2074cb2f16020e5459e80e9167610a2074c0e9075239841ca8b3d04be2ce407c822d166903a659d8185057a00fc1ca8b3d07523984143843b05ee093c0ea80e906c2123a1d6c8e911ce0b921d3c2b90b1609a424541c7918e071a09dc3a702750e5657e8b2f16662cc415c839486d30cdc1b4413b82760eb427343b589ce04ea1b4c36902750eb66d2842c87530ea46af814e87530eb459883a903a6376457e8b3d1676) (ReplayFast.packedGroup 6 0x214c02b81111656214c092872301f62bf459e82091e5a01646a4816108623cfc7af871f107a3e2c1288e61078a0f0c0c78103006a02bc57e8b3d1656214c092872304123cb402c8d4902c210c479f8f5f1f16094473088a5139605444868af715f614c425c80c101be0e3a057c135068214c4173877d0181015e066871f114a272c73a8eed02a2243402b8a7d01b20b9a02bce61092a3cb479f8f8b167a094405781ef00ae39a40d38165024e09fc0ef40cd819a06840748b311ebe094453e844104520302074c3a11e5a2cc457e8f8b167a09447308441097608a41bf8143084a0302066c2f302221c8c73a8e61092a0ea41408d5f167a08247968f5f114a272c7c582511dda04d41a082e7012607ec14e84ef032a05945678297074a0332060cec515ee2bec59889cb1cea3bb414181e10152049c2748eb1041502ce2028027064a023a057c92301ba13b2005c43102c20cc42738cd71656002c10c833703a601d414c81210255027e1cb82dc8117076c1ae407f9656107466b8115042901ee757823109d2082a03bc0bf080a06a418680e080af05fc6b3805702e6097420f4033882a12040194075853e01b4101810480db39d4087805c8047370c13e8dc08043008c010836a80cf019c03484e8803701b403784e88033006400d836a80e339a40bb826b002901761d58191058101660078afd1679003e00782131661015e0fb816080970d0410e832b065d00ce23c8108804b2cec1648264802b080c160834b055e05aa007c0330bda00cc03f8077001e2ca4595804b00ae33040bf8b290182335c1a78219165600cc03f8d7300ce01a4274800f002a03a473081131bae2cec7af8025059239d412f83431abe04540ff815b09ce12540ca8b31053239a473e84dd057a016405f8eaf1d723b4c776835b1d8a060c57e8f8b02bd016659d826480af2cb441e8285167601d43a282c9004e038c07b826480972ce412f4033801e2cec02580271662015c2f78491065610d4452803309861c5c1cb819301d61c8c03c850d06260ad41da815111fa2a2456a8b2d03ea0e8c0d8880905f5015e598800f0096005402c80271cea3d7c59d8b2901d23984660817f00ae2cac66b80c1083a0b2416f834f1d8a07a457e8f8b00ba2cb46a4883d0e3e06f412c8281092a10d42148441088607b41328f2d08a63abc07b811904060ef41a480710642027c1b583ab1da23b940bc83eb1dda11aa02ec04b15fa3e2c00a800f00b207a47628cc1165205fc0608cd7069e2cc459582df167639d41288f5f1cc2015c0c4837504be375c79f84290882110c0f68f2d08a63abc08c82b306d63bb4105405996760d340f8404b96762ce421a400f801e2cd45948b31167617b459581ec804b2cec03b807f05d614041a68b2d107a1c7c2008285076a0d0200fc01f09dd003e59d8b3516522cc40c38b29002a2cd4057805916762cc40748cc11a9205840bf8d5f02ba07b466a84291e5a110c57e839f1e7e3e2c7af82511d62398402b8ec51b5a0cc401283c5031e3bb40d48035001e375c27382810406012c660817f0662139c6d68f2d16522cd42028eb11cc205b41708349055e0fac2358ee51da20b041ec82991b6a007c1fa825c809739d40b28ced19d6117c03582ff041604dc1234025802a2cd4057805916762bf4598839f1d8a2ca40748d4902c205fc6af815d03da10a47968f3f04a23984077808b01de005459a80af00b22cb438f8b3b15fa2cc41cf8b2901d235240b0817f1abe0574221844108520cac452840500ae054425f84b9016604440a38dd704d20b5400781e301c2021403d841b004a0274096816f145a0e54137831b0096050c072805d05f9022e73a808b033a375c07a88f51d163bb408640f5965203a40bf8b3b08520cac57e839f028d022e0778e75002a2cd4057805916762bf4598839f1d8a2ca40748d4902c205fc6af815d08523cb42218f3f114a272c7af8251080a398402b81e701160d040d48eed010a03d447a8e8b021a375c13482d500f6106c0128045013a039418883e305f903d6214832b15fa2cd41cf88a5016608140888dd705aa04ca045c0ef1cea005459a80af00b22cb438f8b3b15fa2cc41cf8ec5165203a46a4816102fe357c0ae84291e5a110c220832b0bde3cfc45289cb04a210147308057011623d47458eed021a375c16a800f0266038408880f7010a01ec238809d01e9022e214832b0d1a2bf41cf871f011602ca0c3cb2b03d905966a48161165a39840cb8386828f3d7c1028b34825b2cd418a896b14be08ec2ac8300821b3ac47c58f5f166a082c0e08ed881eb038c0b2833f0866289414540ef998205fc02c8d4902c2005459a80af165a2cec57e8b31073e0cc46d68ec5165203a46af815d08523cb4220832b15f617bc3468f3f1f1622944e58f5f04a210147588e6100ae0aa44808909069a02cc086819d0976040c6eb811f01ee02fc2738cd50502080c776812d0f1a063407784db05260a640bb8e69058203d2096c19d1bae3cb479f81611d6209cc42986b715ee33b40cb8db507b239a41608ed103d60d6c26e82af05420fac0aa846b1ae60fec772410d8222140438f83e907be022a07ac18703d502ce57e839f061605bc0ef408b8872140c21c844480b32cd45948b3b166202cc59d805906a62cd404583c504c9022e05780151676)))) (q (q (q (ReplayFast.packedGroup 6 0xcac214803d05be07b42298163166a2b3c013805f105a108c248807d01a20a3c3af834706f900f645289cb0f1a1e3c25389130e3e2bf459e8b2b0d1a00f4595868d0f1a1e3c253871f1396009c262882d104a03441e0875f052d00f659a8405031e00f43a380d10ebe019201ecafd167a02cc248401596620004271803f0822016479f8f5f0e3e20f445289cb15fa3e2c59e82511cc200f4000803f00b220f445289cb15fa2cf4013806109c6062402c871f114a272c57e8b3d119e233410483190656064c486808905920b7c00a4089804e2b3c271871f107a272c595868d15f6131428680a70116214c05e8143086e04e423d8931015a0c1a030c3d11226242c06b824d041e090c5458335019e26ac1a88353035208a407b8375077a0e74030845307110186092832b13962bf459e8b2b10a601240938282807b2cd4202803d07a2244c48580d7041e090c545835106a606a4195842903da357c114818f01ee3cb45958cd506ea1a341d88d6709be0184595868d1bae33541d8883d0e8a0bcc3918167024a0ca4060406181121d1c06881670ebe2bdc19480611256022c171837c81132bf459e80b301c501963d88347067901861b182d2807b138c01f818900b222944e58afd167a233c104831906560e0c21b81ed121a24ac25b892f02862cac0f9868d00ae116405386470a1a129a000cafd167a000459880891a92016445289cb007a1e343c784a71216357c0ae8a8b15fa2cf40008b31122605842188219085a36b479f8f5f1f16094473083a91dda2b3c0f4802700be0a94416849115ee124c067826d00c63abc03081ff082a05d423087a903f20192030cdb500c23cb41044089966a07b2032cad5063d018e59e81ec807b00f466b800119823cfc5988d4915fa004c59a8eaf03d22bf459e8f8b04a23bb40318f2d05b5018e0b0841d032e36b46da84310432056c7af8e61075201840518dd680c3139c1ec8ec500e90056465832b04ca03dc25383bd05e6044400a403d8002016445289cb15fa01843a388cd1226035c0318afb0d1a20f445289cb15fa2cf41d18af7019e00f4051816680c72cd40098b3080c30004164871f15fa2cf40308b3115fa2cf400081ec80c32cd401383d7098a0edc1de82f31662044416f8014807b214c35f80dd09f9005622082650452026c04182670a520c8a009cb3d03d90006000849306560164595868d00021e3c3c684a7107a22944e5891301ae00543a380d1008203c457e8b3d041e330479f871f00262cac34689cb114a1e3c3c684a71abe244c66a8f5f0e3e2bf47c58b3d04a23bb40c78507015e00f456783a3135625341b1831a807b3cb42028e61075235240b08431043210b427382811b5a2cc473a8eb1040605943d8808f01920c4426d4013966a2b3c1d184231356033c4128363015610a42418b3105da0c6c3ad8143127204a41bf827f075e076c00981a8802b1e3c3c684a716561a341db8491031a009c41683a315ee20940678145059e0a544e089c3014205240ec81e5126602440ed82850262031c37e400196622bf459e8365000201644678b2b1abe0d4c1a8868d107a39841d48dd7007a1d1c068839d05b62cac45289cb01ae2bdc7308d4902c210c43468cd507fe2bf459e8b310452244c057836306562cac57d885315ee2d2456480dd1e5a07840928219085a139c79f8f5f0e3e20f457e8f8b167a0944776804905da1d6c6b98ec501820a6440680750f7a041c00a8eae807b2cac346800115fa2cf44e588cf041e06a407b803d077a009c1928423067900f60008afd167a272c4528059119e083c0d480f7076e375c595835316620d4411480d715f61c7c41e839d024a214c57b803d15ee2cac429812501ee0edc7308d4902c210c434688a51396035c4898f3f1ebe2bf47c58b3d04a2063c2838f2d015e02cc02480e30e46030201ecb35004e1314093828305e500564a48eb080030164595868d166233546608d491e7e3d7c41e88a513962bf47c58b3d1dda082400a8afd167a082402c8b2b16621014000806300c201943a388cd007a01041b289cb114a233406b89130e8e2cac3468afb0e3e20f41ce8af710a602bc5a4836315920334195400196622bf459e83650001005659a8eaf004e0f5c1de8015119a244c06b83a315ee033c0448afb114a272c42980dd024e25c2044c36502cd00561de81e9159e3cb46d68b3102c21c7c1288e61075213141db82f30e4602246af81ef07fe0964140801506ca375a00ac161032e36d473a8e6107b239a400a8e7d036d03360cd814306de0dfa057c0cf0549012606e804881172cac06a80cb0c82092a02bcb2b10a60d8c06e831480032bf459e82091e5a352466081610862086402c8b2b085a36b45988cd51e7e3d7c4e58e751f16094473083a91dda375c2738d5f0502000423783d70c8e3ac4125820302ca33ac22f81370dce0bfc7628247041500066a48cd51abe39841d48cc102c210c410c8059085a375c2738281080a2bf459e82091e5a36b45988f3f1ebe22944e58e751f16094477680570002009c465832501663ac448983c50406083c0708165006a117c035808a80af0edc73083a91a9233040b0843104320164595842d1bae139c140883d1abe101457e8b3d04123cb46d68b3115f6335479f8f5f0e3e3e2c1de80e3073a2bdc1798723024a) (ReplayFast.packedGroup 6 0x1459a800d080a1c7c41e8e6107520e84596883d0e3e14041a68b010682352466a832b02760164595800308620864216868d000a3ac47308dd709ce0a041018025104a0b3c14a87b1010100966a48cd5000610c410c842d1bae139c1a68b2d000a2cd40b6883d0a022c041a0871f01260b9c6af83ff15fa0cac09d805915ee2cac57d89cf1dda0e740928853004a0fec01680f100a6077402280bb049a08043be80e5009203fc06980eb0496191c0c6402d9e5a2c047af80051d622cd47c58e611d8a0d2415783eb08d63b9476882c105320e34149816f07f90036595868d04d2042c113882b02ae0032013cb2b0d1a2cb40028b35080a1c7c41e834d15fa2cf43a2878d04460e84173809302da009422c8167013a09a4085822700190096088834d0a02049405281cf07360e641c881fb06ba0ab40a180ff013d005600580010a022c041958afd167a016457b8b2b15f61a344e788ff002a23344658491000223fc596800b16020cac57e8b3d00b22bdc5958afb114a2cc434689cf107a3e2c7768745044601e4013882b1bae04ec2808f5f16562cb40028eb1166a049442980a500a60e1401240279656273c166816705b20b5411384d2802b129c07b846f0c8e099416682c700a6091405283088017357c25d801500022bf459e8b2d16022bdc5958afb000a03f441e8f8b04a23bb43c6807904e60494429800b097500566a48cd507fe00041a68afd167a2cb458082091e5a016457b8f5f15f6009c0028eb11cc20ea40ce8dd7000610c410c842d09ce0a041018dad166203f40d0871f107a3cfc1548f8b04a23bb41958265002a2cb46b8841502ea072c0054015853200b45958afb0d1a335400a828d0239005607b8b35080a00540a1833c805b39a416082a107e5005645289cf063a06b46608a8902aa06ac0cd400b9a9233541ff834d04123cb47af8eb11cc20ea40ce8dd7000610c410c842d09ce0a041018dad1662066459680fd03422cd4202871f1e7e0aa408f8441045200547628e69058207ac00584dd01fe01ac15081090239009e0d08001165a001459a8afd167a06640c7819d1bae2cac07e89cf19aa35247768afb119a232c480849104e62bdc6af812510a60ffc0138b3d160208247af8b2d000a3ac459a8f8b13de088c03c8024804f129c07b8264802b2cc414c80151ae2007408481c9012e08d2012ce610752352466a80030862086421684e70502080c5988b2d0e3e20f422082650452021476282830152002c16082990ab235cc0d7877d1ae1002e7968b2d1da20d6c15783eb042e11ac0498ee514fa0782000cafd0002097c59e400180162cd40008b2d09c600fc0c48afd167a2cc401282c906e201da012c0011a9610c466a8003043210b459880251e7e002c59a84051d622cb4271803f0312104445289cb1cea2bf47c58b3d04a239841d48eed16022bdc7af8059004e0f4417a820f1abe0d441a9842907fe063c1148f2d084e0dd41408dd704060a6473482c11cfa07ac15581bf071a13742b6802c804f2cac34684e3031222944e588cf094e08fc18c832b0c8e243422c892f1256015a012c001025e002c5968d4b13962bf47768be116022bdc7af805901f62cd459e8b3100c210c410c842d1662357c07d8f3f166a1014758803f0312104473a8f8b167a094473083a919aa0ffc2138281040600941a88353035210a41148f2d06ea375c14c8e69058239f40f5833d01621372012c9ef09c6229411f8319096e1434486808b125e015c053400b95fa2cf421a8afd167a00045968b31004a2cac0f68eaf05ae375c7af8f3f03d23e2c1288eed1982002c2148f2c801739846a58b2d08223b1400540259ebe2c046d68b311e7e009c0f480011a9610c4596841115fa3e2c59e82511cc20ea477680631d5e01cc598806300022cb457e8b3d16022f84567803f139639d47c5812f006e0b5c0128dd7017201942118388806f00046a58431025e08642168d5f0e2e27bc59880631d5e2cb40c48afd167a2c0402c8f5f15ee2f846d68f3f03d22b3c271803f082222944e58e751f16094473083a91dda33541ff8427050201c438b89ef15ee2c045f08acf165a138c0c488a513962bf459e88cf13320824121831904c200dc486850d0c56050c02f4071849a108c489890b134633041b18319088210a40c983531e5a0c6c114814306ea0d746eb83af0532136c0384073898a03c46af812f043210b4220842902ba08a479681ff084e0dd46da8dd707b23b1403a406593de3d7c79f81e91a9610c459684e3031209447308eed119e2664104824306323cb401b850d02863b1403d406386da0004596818915fa2cf4580805915ee2f840138acf09c600fc45289cb080a018c0008b2d15fa2cf407d80610e2e27bc2028001165a2bf459e8b0100b22bdc5f08acf114a272c032871713de2bdc5808be1159e138c0c488a513962bf459e88cf133208241e683190286243428680b700bd01961268913134625341b184290635018e26284a701e2093448984291346253449f820f00c60cac220827f031e0d8c114831b05120f74039835c80c30b2403b405f8636032c1b1400195fa2cf422d8000807b019c1234015966a10140c7815280032bf41cf871f114a272c57e8b3d00b200040c4803f09c600543c6878f094e2cc41e88913041e090c1a883530352)) (q (ReplayFast.packedGroup 6 0x1c201ccb311b5a0f82016c3e70059004e59a814d031e004c070402d8676375c02d40138442025405c80870ab2004c01c40259d6200d2004c367011e002200bcb3b04360272008c011002e024a004c009004a00b200ac20d00ad002600a80088003357c5978001043d014e6af8b2f0002365c0a7402780a62ca200ac0270142005203bc0a100ed00d60508034801702840054073814201ca012c0a1004902b6050839e815702841bb40a98862048c16540a782fe0b2c59781230002365a050cb3b01422cc2009c0130601029659781b305920f4a050c0a115fa2cca050cb290572116c050848b165d028610d8269090e2cba044c0891651027e0108019078d016e02d8b3a81272cd40c780f280b72cbc5988b2905720154049401380b6004a04ec19d0b160954220822e812708340494097965e2ca410d8b3b0b162cc402bc2b900ae0712049c19d031610aa045c2c10756022c284405f885a017a000c0011651012e1a6806c8003012c0008b3281232cd40e1837903a900d61d584cb0069000e00183f080ef2cdc796841300ed02260258b3300022cba039c07507560f24044803580e600d4048400d801a12ac1d5405380962ccc0008b2e80472cec17a835304c9002e0a78dad1cc2014c1f3805f0046002c1f88091855e11ac03bc3670952009403b40819396093203bc077002a002602a800880bb0fc402e80848097012c59740638c8e08f2025cb31167600042c7820d0389007e66a8d4907fe0eb400f40078102001a00fccd51656133c00f8062809335242188b2d07e2021476c8edb0056105c4c680330091006e6a48431165a01b41d5833b0042006c02583e680cf39d40878066811f12a403b408b80420064148408587e200d40f4808480cf39d4033806b0322105a032ce75099a0192044c3c908750196207819100c9021675884ca80e73b14039408192fe118203ec141022e39ac09e407b88060b14181404582fe01145974079965e0ec41ed40779eae069203ace6b050d00967af8024805b3d7c0164031832a00c2039c2a7006101c6101803080d706541a44067854e0d22032c3330579018e10a8b2e80c305ec01b405f89ce0c3c01b400788c22604003405d80ce0afa01ac5050069016615b81850561015e134848a807b006401e405588da081a011ce7509ce125402e833b0045014e116842c809f2cec26c811a80970a4c1964045808a0582024c32d0455000618b8001166e2cec214404588420cb2020c3ad094500de73a834303220a0201aced31dcd00c67688354805f05f419c402d9f120a8a013cf8903f900967c582a2802b3e2c0fe4013811e2cd2007c357006100361f6806c8017080c1a54003857e1dbc1fd400195fa2cf40008003001a004c1a2800b1656273c57e8b3d17c22bdc46181b512360d8c007401395fa2cf45988b3b00020a6c59a81ec801f2cec46f88d7065610a416e400d95fa2cf412f8b3880172bf459e8b01001d000e57e8b0117c22cb40008003139e00940e3800d0016209c1de80590811002e0068001165a20f438f826315fa002c59d8005166200940e384910006140459e8be115060b9404980410656110c214813f00262bf45808b2d1676001459a8b31004a2a0c38f813f107a01640498263038e12444e78b3d06ae0aec0c780f703be0f540b7807901d6190405488a512d5004e00981a108ce014c06181e702ce103409280eb047203b2009cb3b15fa2cf42148b2d15061c7c195813f08862c0441e80590126098c0e384911662273c59a8265031e03dc0ef83d502de01e40758641015222944b5400d80022bf4580800b165a2cec0028b35166200940e38003139e140459e883d0e3e2a0c02a81b3017e0aec00681a304a60ef40f3804b065611bc0098014801b2cb459d800b000a2cd457e8b3d166202fc0d982bb00aa0004541871f107a0b94020800c804b2cf459d8b390869000e5968b3b0016001459a850115fa2cf45808afb00022a0c38f883d15ee2cac02a8b31036602fc15d8003038e009c1de81a303ce012c1328013005e0104174877d0eee1dcc07589cb0c7a0092013c001165a20f438f8b3b15fa2cf40058005166a2cac59880bf03660aec02a8a8305ca0104006402583ae06ea001cb39009e000a00ac0c501d5004e59685d507c900362208265020600ba001c0bf0005002e5808afb17c20004596883d0e3e2a0c57b89cb1186003400980f9114a002c1de88270c8e01641e581b50da2236c17480c7039a2b544b3401395fa0ddc59c400d80020a6c59a8afd16762cac598801280172cb441e871f114a230c4e58b0117c2016448982d1079500060008b3a80072ce41bd400180022bf459e400180022ce412f400180022bf459e82328003000457e8b3d068a000c0008b2d000a2cd457e8b3d166207b2001c001165a00147588e610752352466a8003086208642168afd167a2cd4598800b16020164280820f088200346eb84e70502080c09d8f2d06560d341a08af71ebe2cac57d8dad0d1a273c202871f107a3cfc1548f8b04a23bb46af83ff002a009c0128747104e0b3c22c829505b20934040864705ba034c564818d0286330423082991cd20b040f584dd0542055426d816d011e00d41c240258002002c5988afd167a2c0402c8b2d0a02083c1a6834102760cac22080271a9233546af83ff002a) (ReplayFast.packedGroup 5 0x1e41f38171000a2cec7588b2f001a012c03a8243075a128c6eb80151651007601e83f11db23b6c12383f7009a0eb40178b31167601346a4801d011208dc6d68d5f1b2e00d45978b3b0a02083c1a68e61000a2cd42ac800e806b2ca426d807d198100be0178072801f375c042819d001e0bd40c7809080330004044805305962cc411b8dad1b2e357c03c83e702e205ec79f80051d6202647968eed00aa00dc005806d006a022402982cb166208dc6d68d971abe01e41f38171000a3ac4005806d1cea043c59a8b3b1d8a2cbc01d810100d2022402982cb166208dc6d68d971abe01e41f38171000a2cd476282130ab23ac400c815906d6091c730808d07e212541d6808a8077016c04383f1082e0bc41d98e61038600841d6802e806b015c23582af00ed00be2518dd7002a2ca2010c0890426001459a855916762cbc0c484e304ae01ec13a827b05ea008c1b0835f0679002e6d680891b2e357c03c83e7002e2cc411b8b2f067614246eb80590759001600b8b3b01323cb40298d5f165e023c0448d971dda07a40028e7516520a6c730802f1656335403c842d006a2ce479f8251166208dc10980271d8a130c6eb8dad0072002c02f84e7021e105c0338eaf055e1564004846b00d6021c03284e90042010201acb3b086900be12f8035119e005c59d8b29165e0b24598802f058600fc0308264806b2cec21a8035166200be0028d491652005c59d8b2f0146375c14d82c91cc20ea473a81e901323cb40448d971dda084c16f8ec5015209942738083017e026c1918281092a3abc294804900a2036c1b5802e806b005c59d8b290536011c597818909c600fc598821300aa00d416f821105ea013c04d852909fe010c01d82750302024a002c017165e2cec0028345165900be1d5802e802f2cbc00b8b2881332cec2144017802e2cca04ac281049e00a201ecec5007900b66cb8b311b5a08dc01640859bb209a46eb403d810a00f41f84093877e0e02047cb37167610a2040cb33041a01542158b3a80c32ca40418061010101ae0f4850a80533b140354021804200640144061866a039a024c9cb04262ca413c809907de25f413f8043165d00d61648264805f0abc1f8846b0011009e2c5801480373cb473a80271b2e352421881230596139c24a82371b5a00bc0308eb1165e357c16f82c90036038402b816902960abc04f8009009211aa018cf2d004e029c27381591e7e365c73a81610072043c0368031006a0abc266800908d60fc476c8edb00560fdc08483f91abe0572004cf3f16722cdc79682510011021e207808480d701ac01881e90831016e73a8065099a021202bceb11d8a))) (q (q (ReplayFast.packedGroup 4 0x54044805305962cc411b8dad1b2e357c66a807907ce05c4000817b165e023c128800b08ba0d146a4802d053e2cb400b8b3b08820cac2808af700aa001457d8f3f1d8a3ac404c8f2d1dda2a0c0038715027e07bc5948cc1004e007c6eb84a300ea00340148025055e01f40048d730902000c2354007802e001459a808903860eec59d8b31011e071c02982cb046e36b46cb8d5f00f20f9c0b8800102f60ffc016829f15f6229412889cb0ab202647968b2f1dda038c5948063080a03dc05a802703763304081802315aa375c003837307f20c1403a8987004a07bc03e40159cc201cc1608095055e002423583f11db23b6c0158987131a00cc0f783f90492375c00a8cbe801f00dc007833b1bae0054594400f9cea272c76280051d6202647968eed00da015c157800908d601741f88417057e398446182768017335400780550015003e66a808f04a20154044805305962cc411b8dad1b2e357c03c83e702e200040bd829f003211745978b3b0a0201bc0348f3f000a2cd47628eb101323cb4776801d0112014c1658b31046e36b46cb8d5f00f20f9c0b8800102f60a7c5978b3b0a0201a40028b351d8a1564758809500a200a40388e61048e01d40258345041e0eb400784a2803b0abc004846b003a022402982cb166208dc6d68d971abe) (ReplayFast.packedGroup 3 0x44070400f800a2cd459d80110149003659d82c9165d002e598808f04a2001459a80891d8a014c1658eb101323cb46cb8eed1cea015404b8dd70016357c022400b80be139c01c806d00ae0abc004846b07e200f417883b3082e39840e180211a9200c2003cb31000a2cd405f80971bae2cec0448ec50426156404c8b2f1dda398420280110592004c00d400396622cec044823700a60b2c6d680011abe2cbc6cb8cd500f20f9c0b8817b00160154007805500160004044805305962cc411b8dad1b2e357c66a807907ce05c40bd8f3f011e09440028b3b1d8a3ac404c8f2d165e3bb422e8345165a35241ff802d053e)) (q (ReplayFast.packedGroup 2 0x2001cb390159000659480991e5a3bb400280010112014c1658b31046e36b46cb8d5f0006335c03c83e702e205ec00580371d622cac04b8dd7007201b402b82af1cea043c7628b2f0012001c235815900b6128c660807e80172cc40018b2b001e2ca2001cb290006002c59d8b310366001459a80bf001a) (ReplayFast.packedGroup 0 0x2cc4594800116660ae40408b2e8003089459d80030156)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008848000004040001000000000000008044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008848000004040001000000000000008044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008848000004040001000000000000008044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 99, 156, 174, 182, 207, 210, 215, 219, 234, 251] 0x800040008848000004040001000000000000008044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
