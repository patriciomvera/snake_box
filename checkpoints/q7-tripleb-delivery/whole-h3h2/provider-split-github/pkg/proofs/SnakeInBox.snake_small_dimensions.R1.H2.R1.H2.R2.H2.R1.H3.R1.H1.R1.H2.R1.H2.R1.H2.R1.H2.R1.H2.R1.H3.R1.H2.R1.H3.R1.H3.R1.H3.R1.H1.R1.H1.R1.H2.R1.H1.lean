import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca31461845)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c437869) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21a433865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc357f2fc)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xc21742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb215c2a853)) (.fork (leaf 0x16629451883) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbbd702de)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba354668c5)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10c145) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea39471865)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcad8e240)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac3284d) (leaf 0x132834))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3346588d)) (.fork (leaf 0x1ca1b432825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d81b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43a869) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb6d66234)) (leaf 0x3603c0600b115c2a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc31833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x17e2ec4f89b)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc758723e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x73066)) (.fork (leaf 0x13a2544681d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbfd782ee)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1722644a889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1b235c6a8d3)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10f18d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a23346588d)) (.fork (leaf 0xea1b432825) (leaf 0x12a824))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4d62234)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f85d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3545a895)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f80e)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x202304588a1)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1b23542c855)) (.fork (leaf 0x1c62ac51883) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5a034)) (.fork (leaf 0x1422744a88d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbdd742e6)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc32863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422644b889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1b43584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba16c2681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c728c9)) (.fork (leaf 0x11218f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x10e1a1) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e42c839) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb8d6a236)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x10e195) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a432829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c51863)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x120810)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12681c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x13625c49883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021f43d85d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11e80c)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b23544c859)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xf61ac2582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x15a2744888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b617c2d81b) (leaf 0x123816))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x105603262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f821) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x110a1f)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11a804)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436869) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d452825) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be344678c7)) (.fork (leaf 0xd219c32829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4b88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021fc3785f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc4581300)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f8a1)) (.fork (leaf 0xba1542681d) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x15629c51883) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5602c)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbcd722e2)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19231c62889)) (.fork (leaf 0xe619431843) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10d197) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3946a8c5)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b435863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3a472865)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcbd9031e)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742d855) (leaf 0x124818))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b6354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c27847)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e478881)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43a839) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb7d68236)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4768b1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc29833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f636c5d89b)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21c434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x102a03) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc0d7a2f2)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x1722844c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235464859)) (.fork (leaf 0xf21d432855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1422744c821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xda19422825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb5d64234)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1181ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c69857)) (.fork (leaf 0xee1d439863) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x14227c4e89b)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x15222414809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc658523e)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x1a224446889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd219c32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a3144684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1161bf)) (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c72869)) (.fork (leaf 0x11518f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1141a1) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7)) (.fork (leaf 0x17627c4d81b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb9d6c236)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2ec568ab)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x13a2540e815)) (.fork (leaf 0x17e27c4781f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da39471865)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc9d8c240)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc2d7e23c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1b434865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13e2744d88b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109147) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2b44888d) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c48821) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219422825) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb355f2bc)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2b452825) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0xd219c32849) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4d897) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc3d802fe)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x12581a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c629451883) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1a433847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4f01e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbc5712e0)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61ac32863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da394668c5)) (leaf 0x3543a8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x107169) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcb58f240)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xba16c2a84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3282d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1942a845)) (.fork (leaf 0x14227448821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1d432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x17627c4d893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e43a859) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11b806)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc31833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1be36c4f89b)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a432849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc758730c)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x79072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f7)) (.fork (leaf 0x1b22644a889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1d439855) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3184b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f89d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2d45683d)) (.fork (leaf 0x1b616c2581b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e2444788b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ca1d436865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10313d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62744d88b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb5563234)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f821) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1be35c4f897)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433849) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11f88e)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc217c2d857) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x16224446889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1c62cc51883) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x1ba2844e895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x1f61ec3986b) (leaf 0x13b846))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d80a)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722644b889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1a233c668cb)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac3184b) (leaf 0x130830))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742d81d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x11318f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1101a1) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a23346284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb956b236)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da394718a5)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x120890)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3946686d)) (.fork (leaf 0x16625c49883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11e88c)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19431825) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be3746d8d3)) (.fork (leaf 0x10c175) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x107147) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2744888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822f45a89d)) (.fork (leaf 0x1b616c2984b) (leaf 0x123896))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c53867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f821) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668cb)) (.fork (leaf 0xea1b432845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62744d893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb4561234)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32462845)) (.fork (leaf 0x10aa13) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c436831) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x18620c21803)) (.fork (leaf 0x17e2844f88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3783f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc4d82302)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045c8a1)) (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1662ac51883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5702e)) (.fork (leaf 0x1ba2744d895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a232463889)) (.fork (leaf 0xe619431823) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x13225c4a889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21d439865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de39c678c7)) (leaf 0x1161ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d2394628a5)) (.fork (leaf 0x15623445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121812)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a81d) (leaf 0x124898))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20238460881)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e434839) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb8569236)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe618c29833) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d4568a5)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ce39471863)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc8589310)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625449883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1de1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc157b2f4)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22844c889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1d239c728e3)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xd618c2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122894)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xc21742d855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x20230440841)) (.fork (leaf 0x1822844e891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da374668cb)) (.fork (leaf 0x1ca1b432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb6565234)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e821) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61d439833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ba36c4e89b)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13422843) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x202384688a1)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x72064)) (.fork (leaf 0x1ba2744a88d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1be36c678cb)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x118a2f)) (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a473869)) (.fork (leaf 0x11718f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235469855)) (.fork (leaf 0xda1942682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x15629451883) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x87)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba56d236)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea394718c5)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xca58d240)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c69857)) (.fork (leaf 0x108a0f) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f42e83d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc357f23c)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x138840))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c147) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa021c9c13d027e0a2a1c2ca690ac10e062c4855886eb243c488828886d70e241c3828086cf15cc3d4436586fa0dec140435f9e6a3d12175c2eb1b310d761758d9686b70bac6ca435585d6364a1a9c2eb1b210ace1598cb2869b0acc658434b856632ba1a4c2b319590d061598caa85770aec652433f8576328a19dc2bb19410cde15d8c9e866b0aec64e42bf857e321a199c2bf19090cb615f8c8286530afc6404323857e31fa18dc00b18ed0c5e16e8c1e862b0b7460e431385ba306a188c2dd18310c3e1608bfc85970b2c5f6430d85962faa167c2cf17bd0b861678bdc857b2f3c17082bd17810c2e1708bbc86132a7c30943079536181a17cca9d05f105de54c8176812b2a6404a4305931e2dbc4c943038dfe1c0455f43018522192448b863e85ff04cc55142fb9b56218c6d642eb9b1a00046c742df99121d0c64542d183e62a9a018caa3025e00c409a42c797ea2fdc161c65315510afe63d829518f90aee64c8c9b031f063c55342b999122bdc64542b5996a32dc0dec1bd154d0ace65382a11951038e34780e31555048e6338c6518722bc461d411f989e047c628400b801631846278c51024e002c16d82dd18c2048c6078c1f1862002c16e82c118c2048c6318c47189230e461d8c2d183a0bac606412798462bbc612412398a2313c6028ae3180d002e17d812305ba308416d8c1305a2300c1658bf3024e0ad415c82bb057e0acc0058f431e822e0a005c00b17210ace1598b9e857f0b0c5d442bb857e2eda15cc2bb178d0ad615a8bd6824f0b1c5f2412385ba0b6c16082cb059e30d461b8c23184a307c6078c11180a301c5ff8bed17be048c15e82b9177e2f045dd8baf024e2eb2091cbcf17922f2c09182de85f70b7416d82c11896313461c8c3b05ce30c460f8c1105d72ff45fa8add17ed0b9e61d8c3918462bac61242e185c22eac1478bac85c30ae45d742df8d9a2a8a16ecc150536305a16dc2c105a23002160c2db05ba0b0415e82b917a22f4c5e58bbf17822eec5d7812117590b761678be085b70b2c5f742d185a20b3c1638be285a30b2c5f842cf97b2000c5ed42cb97ce0a445f442c7856a0b045ea42b585760ad45e242bb857e0aec5da42bf85860afc5d342c385860b1c7a08f3f17010b1e0058b8e85870acc5ce42c1856a0af45e142b585760ad45d942bb857e0aec5d242bf857e0b0479f8f3d16fd0b060058b8c857f0acc5cd42bd856a0ae45d842b585760ad45d142bb85760af479e8f3b16f90af60058b8a85770acc5cc42b9856a2e8415c82bb1e723cdc5bc42bb80162e1a15cc2b317290ad615a82b91e763ce45bd42b980162e2215acb9705672a745c9400b95322e12004c0091676002a158c0091672002a157c009166e002a156c009166a002a154c0091656002a003c009161e002a002c005159e001a150c005159a001a14dc0051596001a001c0051592001a000c001158e000a14ac001158a000a148c0011586000a147c0011582000a146ca9f15362aea145ca9d15322ae2144ca9b153e2ada140ca99153a2ad213fca8f001509f6546800a84f32a2c005427794aa002a139ca530015099e528800a84cb21cc003426190de001a12fc86b000d0976434800684b720cc00142499062000a11dc82f0005088e4168002844320a4005421f904a002a10ec8230015086e410800a84331d6400342138eae001a0f8c755000d07b63a9800683d71d4400341e98e9e001a0e7c74d000d072e3a58006836f1d2400341af8e52000a0d1c7250005068638f8002833f19e4003419d8cee001a0cdc675000d06663398006832f19c400341958cde001a0c9c66d000d06463358006830b19a4003417f8cce001a0bdc63d000505ce31d800282df18e4001416b8c6e000a0b4c6350005059e319800682cb18c400341638c5e001a0b0c62d000d0566315800682a7189c00341518c4a001a0a7c623000d04ee3108006825317ac00141278bca000a090c5e30005044e00385e10009043e00385df0009043600385dd0009042600385db0009041600385d9000903fe00385d7000903f600185d5000103e600185d3000103d600185d1000103be00185cf000103b600185cd000103ae00185cb0001039e2e3800881cb171400440dd8b7e002206cc5930011035e2a3800881a3151400440cd88a6002205fc44f001102f622580088177112400440b98622001205bc30d000902d6185800481670c2400240b1860e0012057c305000902b61808004814f0afc00040a58576000204cc2b90001024e1598008811b0abc004408583460012041c1a1000902060cf800480ff0674002407d8332001203dc197000901de0ca800480eb064c002407383220012038c167000101be0b0800080db02fc002406b817a0012034c0bb0009019e05c800480cb02dc0024063816a0012029c0b3000901460588004809f02bc0024049815a0012023c07f000100f603e8000807701d4002403980e6001201bc06f000900ce0358004806301a4002402f80ce0012016c033000100ae0188000805300bc0004027805a0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1fcc55545758dca2a8a2b9c7ed1555152e3f48aaa865b00242e442cf955e28e426184ae809b01343028aa4824f0cb40938c6f18e2319c63281230a96049c637812318ca319c63886f71546314462a8c3f059e308c0718c248a972a840a28aa3189e315461f82cf0627308c34f8c24824f152c1898c51189e049c1898c4f0aea152c2b982cf1882309c18884f7056a0c34170853106162ee45698bba8aeb0c4c627854b154230ec61f8573059d049e61c8c3f024e0b3a2b9cc2301963092241ce4d0906393a0edc1db154915c6192832b05010b06558858d1562063416040df81be036c140455f95421ff432883b28abb2a9c0dc818705a1155e4c68b6d132515565538181040207f22a9caa3054601640974551938221e44764135826a2a8a2a7c97112ee2afa298c53117990c4e1898c5889ab1354784454d89aa3c1a2a5c31318b50ad615a8bf889ef13dc604454981520a8c11e45479c9a25847274545845e110c36f81308a87001414545419ae608bc6b845379a8e3494696452f9bfa23ec6ff44eb80020dc427644c98ff61faa1b1ca450a5e2ac218dc18d09710186030861115450c3e29682e685ff0eec275828c83f707ec55342e78a062c6427d42dd87422aca16dcaaf05ae15bc24b42ab8a6a06ac283429d8bee22da117c22f053a0aac553429d90322a8a117c29d155508b6117822d05010b1e5578511092d0b0629c84c8857f0a3c2f642bb95521ec45ad87ac85731ce43d442b3922e2454144413995460bfc5708138823f0f641ea8abc823b37f41b18dfe81d326445b9898c80170ae429b82b305760b2c64b82bf061e0b1c00582c105b60b7463b8c6518f2308c173811d184a308c6338c6517ea2fdc07486a5154104765fe8c11023e30946118c6718ca3014603811d0d862a8a08fcc1f181a30746198c47023e3172163c2c7185a0c6c0918c42861f0c6c091830f188e317c0058c788a6f06d466042b999aa334c29b8cc30572331229bc2cb19260cfc1a68333836a32fa165c3330a6e0c4c62f82cb061e312229bcc75062631646278c5118e6319c5798c6486270b2c6228c4305ce0b3e15e8c2885970af41638c2e857b0c4c29b854105960b3c29882bc8a830ad45fd453789ee302a298c53115462f243088bca8a632f240308bca8a5335fc0038d808a4b36e40028dba8a47371c4428dc88a4314845518e7d088639ea290ce7b139639f228ec51d155e3b7451d8eda8a3b3b6c28a8edc89ab2acc78284d51e050c5e79282b11e4d0c5679680091e5d0c3e1638c33062e13dc16d8c0e858f0c5416382b5061d0b1e27b8c0c856b2fd45fb82c701222a820daccb5036a32d415a8aab0ec232da0dacaa5036a32da17dcdad05f62ac417b8daa8a131d043d444f9954e081402a83c289ef30140558c0683ef21fc4d285f5116d07ce55381f300ea07da27ac5ff134a10d2279c29b051513c64d285ff10fa22da276c2ef064a0b12275c843117d139e3d78aa889cb1d043d744db86da1edc201436d8f761efc1dd436986da0da414544d981420a2a26bcd371a721f0c55444d58ae2130c55744d38abe2aca265c3c7015e0f32264c2f5096113163bc8aa4837b06f43b08aaa8987299c55444c195461b940c284bf8de20a3225dc6bd154101860308aa6896f130c262828a896b143428c8abc89672424485828c830b2a8c37281850dc112be4f58aae895b1c3c3888abe8957286c50b8a1514320a3438484a78e162afa252cec1143a3b0a251c99516aa265a250c503163613f2225c373089512764db89bf157d096669b82591a71126e3c4878f157d126643e8288892b3c2c2c78f0c86b314ac1ac448590061faa241c96f12d20a321e4caa7079214dc240caf903f111f61c583830d0211a223dccf11a0d0d6617a835888f32d0c3754137826e2a8a23bc52b09f511d629684fa88e72a9c0fe8afb078511c65068b67142111362268aa488df1cdc396417f82fe0654373446d9dde0ab4778426b960e09aa235caab052e10821bfc37906fe11a643c899488cf39341ee8e4e88cb3b047618a23144a0a32231caa3054604e2230c1391545117e1b9855e82672a8c56f813288bb388471b445b9d0e0aa474444579e1e115a22ccb230ac108ee558885d0476113a219c4331e31115e2198f1688ab285c50a8abe88a715bc2b1444f941e2ac216cc2d9089d114646a88cf1171113e4278aae83d32a943bc81e90eed084e1098aa4889b07c40f587748397072c552444b8ade1572109c21303da1dd2224c3a916260eaa222caa70a6a0f0a21dcec1098e3b0a21cc8c711a622e221ac8b716d622d2219cf13055e3c520e5c1b703961dd2217c9a5083910b647b8a33117110062008aa088471a1c35b44219556089413441fd83fa2a9a20ec681082327044c84409833607ac146440391ea23dc55f44018d6e2d3435a43fd90c62ac21fdcd37049e34e21fbc8e716d623921f9caa110060fba136c26d155509a61348aaa87e3157455943ef9542269434686b687d70a341dd885511d90fa6553818d0a5a0b421cbc321072d0f9e0c684b087c70f6c1eb828a879329141e1c1f7154d0f063da83ba877b23a45b388ec877723e4479828c84b7096c14489d515662abc2b7855a87671aec55043a18b0e15621c7c95b07410e361c6838f05010e864af828c87371afc5504397863a)) (q (ReplayFast.packedGroup 6 0x192c4d283b28c73037c31c46a78322066c2c846a5955e299442585c688df1d7423746939542193437783b28d230a341dd885711dd1a3e557859f0b4e211439f828c84c3169c13084ae8d0b266c4d184548cfb274c4ea82888cf720f42e44679837606ac55287fb037a15e233bc5110cd119ae4e9866a842303542bb420b841608441f146759432286c1464673907a13b2338c2c3154119be11782970b6d091e1228ae5048d12065538481078519b618f80d3008119ae41f84ec8cd313f458185048ccf0a4c1528abc8ccb18fc31d808f0891198e16682c48cb300fc06981a90069195e17982c488a7114c5594655844a16d2329cab30b12175c323c22b04520a02321c8150fee16da31fc201040a0f8a31ec1870b6107660ec8afd03b518ee1008205051518e621b840c8aef0a5c13d81a704e9130e2618577155d010602081bf0069187e34985828c3b0cbc19882808c37395c2334337866e390a30bce2b1c8517be7158e3c8bdb380c70c45eb9bb237b2294cdd91be5148e29485228bd334f46a845e79a7a355a2f2cd151a51178e68a8d2e86830d0468341b5836a338a2a0ccc919c514c60da8cdc8a4b332466e4353866e17bc71f4337866e17b47164337861a17ac70d430d85f6150470242fb85f614946f742fb85f60c3419b83531b450bee17d8dda861b14c418685e91ad114c628e85e71aa5147628e85e51a7d147628e85e31a55147628e85311a2d14761a0851d1a110d0619a834119e50cd60da833519bd06d619181b5199513260dd8aab035607042648aa48be7207c30f453f939a187227bca4b0c35138e53a8a7289ab2a1430b444795061c6217ec44705f90d7e29f84e2857b0af42f942e1857a315417084f718d90c8e15e832306be315a236c46d09a9148629084d48c6f3afc76646359d7e3b2a319cebd1d9518c674e8eae8c5f3a74756462d9cd60d6a315ce4b1cb918a67258e5a8c4f392472d46259c4238e2311cdf91c1d18866fd8e0e8c2737e470846119bf63842305c34b1bc90bae6ae82ea8c0f357c17546059a6a3522300cd0f1a41002e0058cfe8bf3002c67e45f398aa0c8a15ec5f3057a30aa2f9cc2718810c5678e8314869b3c6c18a433f9e3a3c82199cf1b1e41049e0938ce68617049c672400b824e002c67442cb86163332093c5f306660d3419f8127059632522f9c30b19a117c61858cce862b3c7c18a44339e2210ca26aceff09a9153677d854c88db3b6423645219dae11b21aeced306b90d6e73c835a86ab39dc1aa445b9cea116c2908e8088b7116c74645ef9c5217b670b85eb9c0215066f5852585f6375a1a5cda906950d266d383488677369419d45239b420cda17dc3530a4614946cf82fb1b5d14962928dbc8a47148c6e542eb9ade0baa194cd6d06510c466b583108a53359c18643538bd20d4c2948d650a8235d2294c5291b0517a66a785e79a76179669385e39a2614c6682851d99de0d0666d8335836a331a191cc6b05c106d627b81b506820cd46468c69064506d60da8cb889ef314c1afcc2718790ad65dd82b4862f2ee415a431586be0c5418b8f2a862b0c54799435f86be13dc18b8f2889ef0c54798446d88da3bb428e8ee288db11b477b435d86ba3bac28e8ee086bb11b477a435b86b61484742435b88b63a421aac3550a423a0a1aac45b1d1d0d2e1a5835505f636da1aac5251b890d2e2918dd286930d241a582fb1b690d2e2928dc28693148c6e8433b86760d2417d8db2869314946e0433b8a46373a19bc33706760bec6d8433b8a4a36fa19bc5231b990bae17583370a8235f219bc5291b150ca61ae83290a8235ea194c5291b110c461ad83110a8235e2188c5291b0d0c361aa830d0a8235da186c5291b090c2e185834b024e324419d430b836a32f2170c2e106920cdc1948c8e85c306d465d42b5862213dc15a830d05c20c2c29845e18e8a2aa22b1cee506c63b9a221c9cb08862a8a0b6c2950372061c0b644ed8002220442e88348147000427640878522030c0518086895b2acc2b785628897112c559446f852a11ba255ca15142e12b425545df845e206a1c5cab307160e021d0c3a115650f3e1e68b17079d177635087970601176e1e88ae10795176655487b116921eba099c133026d05fe0bf8aa281830a6c06045618ac22aca2ebc559156517562b18ab2896312c455845d38f5a2aa22e8c7ab1551173e3d88aa88b9b001c41545cb8efe2a922e4c00110690ab61568a568b8f27b455745c594162ac22e1ca1315610abe1578a7a8b83001443a45bf94122ac22deca1115610ac615885c0822f045c55045bb8d6e2a822dcc6b9154116de3f78aaa8b6b1fac55545b3853619ea162c0010589125e24b8aae8b630a540b645af85421d6a2d6c291010d04460888aa08237046c5504115822a2a8208cc119154100d6147803483f307e4553449f893e2aba25cc4b9156107d60fa8aa683c7078c55241dd83ba2a9203cc00300f107660ec8aa483bf077c55241e183c22a922d5c2950e590ade00382b68b5327bc55745a793e22aba2d2c7751549168e3be8aa48b431ddc552459f93e62aba2cec2b1150d166e0048a908b331fc455545978f522aa22cac9e9155d04c60988aa2825f04bc55145938ab62aca137c26f155509c61388aaa8b231b9c5514583852218fa2bfc6eb154515ee3708aa28af3) (q (ReplayFast.packedGroup 6 0x133e2678a1d156120e635186a1051120de0978ae7026120d63fd859690670f3458a83ca90630eb456d83a6890b2aac3568484905703bc075882b155520be05483cc905b02a455146718ffa19442dd4091812219c2414caa50a3620a2415c7fb0d5a16d240cc819154d20a602581da904f000c14645c990be1722412caa703f22b540fd48238d1a26944c7482190fa19ea40fc6e30f15206e0de850090330154409c2a305a1200634d8aa287e72a842ff83f2822b2a843fd8801154a011408a4811954a05d40ef480d8ff620040ee45e1815204c20bac1750bc22aba018c80d0062132c14540cb81961a7c55146f38a5e381a34ac6950de52036551813d013e04d2403cab3044a0e023fcc43f0feb02a41e344bf8dde12fa0a1c879134a26420a0c14102862af23f9c37105e6198a3f8c0b905151fbe5528511155e1d0451e85a08ab72acc2b7855a8fdb048c1918701189d1a5e34b875f0c1e1aaa167caaf107a0b3a1d1c3a316420e923f5c9c10d3626323bacaa7030608040fc472d85420a3238cc59916aa15e2389c0c901c22a8407185788ac71c4c2b187748e272abc2b18ebb0c6e1ec438942df8ac61cb47498e0d1c3e381c38c42cb85be33645538aa5198a1d3c1658ce119e918b62b187128be31cb4316445b8e5a116a291c2df0be11476397852286771cbc19d42b585be0ad428e8d5686931cbc1a4460b8e5e182a185c2df06151fa616f82ca836b0ad416f81b4824f0b7c09342fb85be1cbc15a82fa86a70ad439782df06a50c3615a82df0e5e0c3470c4531856a0b7c29847e7856a0b7c28e8d5086830b7c15a8340866b0b7c15a833486470b7c15a832282470b7c15a81228c03002c300433785be1cbc15a83368a43158c290446d8ac611b21aec56306b918c674986308c5f3a4c31743558e5a0d521adc72d1cda0d6a3f1ce931d311f867498e9a8317062c2d847d985e60f1a0e2c18d0489070e0e181c505011f4629b87cb9a2234623dec7c10f7a0a323e4cab1051a19d442b844e87fb291427d42f785ee0ff208bc11915a2045a0c4c52d03120b423e1c1f5160607f23ddc535037e13ea3dbcc670dee3192170ce2708ce0b823dacaab03760a5c13847b19d8e3b242528eb31d691ebe40485a08f5b3b043c58ec28f570ad416f8cd906811ea64dd89988f4f146c0d585008f3f06340fd476f8ac63aec3b7863708da0d743cec4330a9a115c3cd4793956211c44308455148616fa3abc87710f60a22268ca1d09a22ac22fcc7fb1551002e16f85f90eae335c18b879300151d5e185800a862f1d3c66142df99120c5c6448c8b0eae0b7c554475782ea2a9218bcaaf0bc2322a15ac2b50eae2a8430183168e5b39c4737872d136a2a823cdcf2306291e4e16581268f232ac417a852b09611e3e559858508a51e2e5168a2b0519107e20f842715791e26215840c8ea31d4416a828a8d871b0c55742ed85da0f5c2ed470198ce051463246998d2a1a64144405b80b600fe01f803485870b0c32883aa8de32a8437885fb0e021e1e5a285b88e031c04550477f8586194422444c195460a3430684c08d1f2abc5548105021a1cfc347821909cd1df651d85158a2a2aba12fc8b904be22da0f5c59703d6174a37dc2f10589010e02180348df31bec37c8abe8ef7144c27e472787761c9a38cce1d1c6a391438c477987760a3442288be8eef193c17f436186c20a2a134caab052e09a23bacebb0c6e1c4c3b7cec71d9210ec7588eb48ed320dc2e4476199d6085c676475b99b21492170ce2f1c82394a15ecaa90ba22d5c2e94123857a048c170453b8c1a14ea3acc08f0c751d5e18b804d05691d56675878519d91d4e7608a2d1d851d4604783db08911d3e675820919d90fb672683ed1c9d1d36552873b0f0a168a3a5caa3015204ba156c2ad157d1d2617984b08e8b0274060473793c6165a398c05503e91cbe6cd82d91b391cb673784291ce11cae69b87bd1a711ca639785aa8e3318ac30d862d1cce18bc1aa87188e4f0a3417f8843168222f2392c73f14361652391c7411549056e42e844e82ab319c632815502b60a2a0f6c1ed09cd1c860de8aa484d306ec13444218532108238fc3bb051a1c6e42a88ee82b316840ac85a28e3318cc74d87131d521c5675c8ec687eb0fd414547138a420d74219854d0666115c1a647119a3234b2385c8b916c222ea374c52d0dd11b96327893882cb2a842fd88b90dca05945a284ba8e0f19142c1426f955609a457f826e8aff15fc5a585748e0b212c45b8161117d1c062fd86f109751bfe28984a08cbf2a8c377865f0b211bd62ff8a39116d1bce33085828dd72a844d685ff1542194440485ba8dd306ec27d46e78b1a06342a44265851a099412f85948dcb05940b085b88dc7165c0cb84e68dc32abc33a868e8a770ef429d46d98b12175a067c0cf01a60a0236ac99d13521152367c3630a6a2392276c84109d91b360b185a48483090457c82428d8b08ac114861c8d871cfc51685948423089410842d585aa0f5c1d6415f835611d20aec15f02ba2af235fc54b16ba16da35ec5f5057d1aee3348aa68d7302ac054857a8d6f10dc064840c8d6b205440b84548d6706142ba81650ce911c62388ab08d5f11d455346ad8ebe1d7414446ab8bee0afa29dcab1031a163416088ed11d20bdc29d84b08d531a6c55087fd0dde) (ReplayFast.packedGroup 6 0x243c3f343418196243c1a0433581960cd2091c0cb024511ee487847a8c03243c300400b921e002c6878d22866f0ddc48780cb11220cda219c4950865115e24a8456926b0ddc70e4933921e3432498c90f1a1524be1bb8e1e925b26b430185ba90af215c3488b4311d511e623c85909257271c3cec60f11c9136e55985670afa17521e0c4db0782100a341cab30baa2c242c944bf8cfe12fc36044c1813a04c2070c68301c216da186caa30cfe271c32f84c085f7243c1bb80cb05f617b4438830c8f171254236879c899f133c14d878a8b1b163441f4929921e032c298847b062e0d022f3c5e70621249e4e08360924b130c245884b0b3d02e605c8085051502de035803b016d10f621e832c90e321c46f445379a6614da491caa911e623e41dd891f8c96245620489109227082c106811e92230ecc59f839a83db08640f644098b2e10242e9417182e218f2487cd01044e340a485c51b0cd11f466928d310fa1220e4288eb891032204441828888972acc2c4844a858f2abc16b82c68bd317a428e449f955e0b5c2b7849e921326f44a7857a853334dc1298d3884df2aac14c80e104dd241e14c81b104f6031c13a47ed81962a8c628870106691f862c485488647032c5518c4f0f6e0cd2189c0cb06461fb2065cc23184a0c4c0658aa28b97346c69685ca844f089c3f08aaa88bf162422f49058d3e37d2481c56f0ab62c242ea48ff8f2a1e5c14443238646048c3db8c5091fb146c27f48f7889e2da42de47f58b1a1fd23fcc2f50b1a1fe21e7c3db013e0f3a35ac1750b9d0da61888d411aa90ca66fe83691bfd0206040828a80cf0e9403383ac8623224418842eb9122181469982eb1a8a182c6ac86230652117434f86271bea06a470586331c3e1ad4316451d91221472478c8910651181e448860691c3224417542fb91220bea186c8910619237614583e305a60eaa3dec681134a2662123c7bd048d236e17282c491af0f341e5844305ee23ba46aceb11562116c75c85630c6e3a943168ea1094a3b1a3acc3ad07520b4c3ac48cf8ad215b439742b18ada0ac2466c5130a0123260c684bc8827104c1b7840c918b1df4289825f118717fc55244d187760bfc2fe870a899f133c268828a91831ef455447b58a3606c427e426995561ed45748268916b33ac3c68cec8e571cac55448b19bfa24146ff45cb9a8634442f245c58efa14442ca45bf956216fc5bb85c486c3267c43c84a2823b37f46ff811d06c1090e2e58b410b4505d60ba8aa880ef090c03b823c80ff01fc24f48af8cc215ea41fcab1031a20fa455c9bb08d1118604e84609147005c008836a896737f42598dfe912b2ac429c83e68e1f02a421b83c68e131c2438784649123358c1438d60824f049c66c8ce086ef385470983768d0f1a1c1804863955e1d0442587038b2a1bf65bb84ae82c7058c14640af8dfa1c0c14640ad815a02bc1d540b5817202d41d5480f811e044403583aa8f331e64559858706f215621f3cab10b0e0f9a02dc1b300b5202e55785c716c6169a3f1caa703560b423f0c79915511cbe103820315791ad67198ec71c8a3ae472b887510a109b66628541154a33d467b874f19ae149206acaab01aa09ec135caab04d609b22f7c2b310c510862108aaa8a8f394c72a85471c7617ba10ac83d0de90836106821507c51ace52d82ae8c0b18146928d308c6316e40ca85ba8c5f2a8c35a86b28be317c4318435b86b618c219dc35b0c5d0c46188833a86170c2c67c4127824e33ea318c7e10c61116e3f08eaa8697116c7288e6486930d24397834b1bcd1d161a48de28d3f0d246f0445b88b61f8a1aace6906a91a0e065868315451a76065869f15450a1e34e8aa9101e0a1c550469d954a202c554426581961a74551416795522abc5528741147a1b8c2d184e702ce07c41324137820a04da010c0210e891fce4d688908e331c6455541158ffa04523f7c51b0fdd016e062805a831306e40c444ed93a613b2357c1bd0d5d1b6655987990db1190e3218aaa8c3f1e5c324861e8ce7274c33940418642010233bc31f0ced0c6e558858706351bee19286fa807f016401f472d863a1fca34ac91d0d290da64808369120a1cb2263c4df098d1f0e3e18aa68d7f1afc555466b922a19aa04ac09101291506291854091270dc41e948918ca2222a447c5fb1179222e4258a65127122261cb88878a2213f243ace6706a904de55786750e7e171a071c7390b55032e06580e3154104d6551813515aa04da0d4c5f10c5d00fe06281a9007d1186551813515ae11822f9c5f3149921ce3f18e6308b51ec65138ec28293052437b8aa28f372abc74f8ea51d7618dc29084330f36115c2a687b106b921c66fe8b1f1bfd208e411849990fe12622b0cab30b262c942b0471b93761c6a437caa3138215ea386c1450e1a2a8208bc117154102de05b828a90db34b46a047af954a17fc3d747ed954230ec3f643fb93822a8a12cc25907f62af23a2c3930e8912e625880b1097121ae48d891d051121a633a85bc90cf2a844048865954226942ff85b890c726844c747439a6e1ef469c417582ea1d0c55248278186031414044c7898e1374558828b1446209a42dce5710ab3b1c7338eb906aa21463f08ea8909f02a4419484d8a6a0b42423c7ff146a1672420cb11075120fe558852d096120ee558852d0971)))) (q (q (ReplayFast.packedGroup 6 0x299406a819d07061b640c98271065e0cc4329419d954a267c43c80d50a66149c0d5892506c2110c4e0858915460a8c054870b00b201540f78549047e08a4115836b050220bc1e384cb00da029c14584fd0496146408f419394ca21e44cf884b0c9e1b94135888b154606740c9819f0d3627042c885d30f8a2662137c3bb04de1a42138c1ab09fa09ec3be85130e4a0eea137c60d0779097655385350a5a2ac455283630aca2aa40d58aa108420de43f98651128e29943398879133e212c13787fd0abe19c42e5819d0bf609740f58aa3071e26cc348426f83562a842108aab04de11ac14b82251546102c13884fd050e1a4c1fd49b3888620ba4d8ca2f142a167a4cbc31f121515965508aa710f22a940d5899f0d022a8c21088ab132a110c554894713510fee532877d0a36144c39282fe84f706ac27e890b132d09ae2c48379082e10dc35b882f0d8a0e642b241b18e8a37d208ec11d0965021e115808681ab2aac0d8827b10f609ac06a83fa92bf19443fe81ea85630a1415846e592be1b924d7c1f1051926ae33e88210511261619d89848b7b19d433e85bc93530dcc41749978efa22fa0fbc77d0a3607da42cc1a910b1224622e890912ed20be2c4882e87f71a741fd44af851219f439c84ae8d031a0444843fb87f626524adc5890452256a4c9c229074116ae11583a0869b1ccc2d5433386660d324c5c8110b2d261e0d4861b10b113ce1b584f2930b0d5438a4979954226b42fa867085732aa43ca87fd057124d60918524926737d4498ce0b121122c61c188b0871b0e3416e415d98ce057463248b18b0a175a2f5c963126a22c42f587430bd124be6ea85ac925b0dcc08f83cc924b26ec1b046379c8e395a09ac0a9026916b6294852f12c510ee22d879b1d7210ec76386370b59203e39f85ae8eb310943ac46079542203a1a4c6070691238647083488c17181c305443391c2182a19fc433067d0cce21983328c4b24bc3124915925e38d2484c92f1c650c2e1858932824f049c49948f19ab623c2483ccf71261240e48a8aa091ef25e4559447d934a11f246bc9091545231641988d68cab089c32a468b8d162a82210c69d084121ee11289068b1b16345584849925a2a823f3c90315651f863be892488bf117c55947098a22231209bc10d026d008600f80208d2f2444550418991ee2ac20bbc87b0d2d04fe0c48aa6817305d40bb407980da02e2022c045027e081402a80788a3b212428e40af98ce319405781548b972a844d686710bea23fa2a9caa1095619d4326891085c70b8c162412f954610dc054812f0aa6191a097caa3086e2a8c15180a9025e1f82260c7e70a39129e55181490981091611e8051048911967608ec314423b0c2328709143e129a2e0cd250b950c461c786750b820a3215ac2b5062119c63388aa092f315bc1b286828f7304a414444d79a6e34e426b87b892ef189c72281a91cae216643a87159d622ac45578e9f094a1c5223dc47b0bc5212668887e684df2aac112826e8b83216442485c083c3078456881de85970b2c498426d84da24c249ace0912690bee5538cd90e9e0bea4a3cb290fe510ae2158abc89e7251c32944df908623cc45e42df9d420b7a08ec2a1023913767608ec308ca137c26e84f2815f0014057493b906e2a8a385c93b1545094e69b8d39034b094c3854171834a05c24bacab30706194a41bc0a9054620da4b9c1130212043c3e4478b9a6e34e43a1825704a6150a3b7ceb90ede18dc7528ea1094a1e2a184c0610611131e51284c692c333145528aa719b21d3c4b046f38de624d24b8cdf112c523ae4758aa292a337a4297895087a30dbc08f83d092df356447847d98b0a0a041b587d892d333d449849639c0e24d2181c3030ce92586292847a92bb013402588b685ff26b417f495b830e15224a7ce0b0c4e24bc0d48e330c6639144a7495988f6346a17cc2f705f1254e23d85e489b30f8c26c49519be20b7a4a7c85b0c5913661e883cd05d213624a4cd5506211e2e76385ad86ba1e2a04dc09b0b59251e17782c48e2b18cc42887150c590bfe1dd82fe928b17ec45c44cf9d82133c7614943870e195a304ce311c82119c729404180b203140204171845205c21e0c73b0ff607a42d185f703e223fc2ec436d86da0f022e1c4d50c11039e53585c281cb2a8c05480e7027203940a0454d8a9a0a02073caa30266039c41b493b815220da073c0e7028124de3fd8aa88c3f0a24330861e8bdb17ac2f64923906e2a8a429cab306f2240a284caa914ca14221f0cd3704ae34e20a3c14707c203023b4c8530ed1243e1c184190d6d0e061c183808f731ee455f48eb828204e246ac227044a16d2210c68d0d021084551489193822652097c1ef025d0ae63288a6505711c2e12b828a8b3727242cd42ff8e1617ec17f440185360a3212ec9ad1552194420085fb03d6245449188430f56097449c485790ae0a3223ec9c108f91a2e34585f50b751eae4758b4311dd15361b580a288af153422b44959342243424a45678ace15ac55e44958d0226f44ca4377892a2352175c377092a0baa3cdc4950f35158e24a85628edf12543b742df86ee125416f40cb921e032c3d5462d892a18b22f6c3770bd90ad6065890f056918961bb862488bb0ddc22e41b5819606d21a9c377121e032c44883528a63032c29847e78196) (ReplayFast.packedGroup 6 0x9361268aa6841f274c107483b93a61722246c52d091915762ae8aa68c931924553480190762aaa213c9b715550aae18c82aa8563109c15845ab8b562aca392c9b1155d152e3928aae88b3264c559442b91622aca1bec363148d062e114818a81e32acc22c85d6812b152c555408786fa021a01ec03d01e2025209ec08f0279028e1c380a2825f04bc555405b8656016a1f6c3ed1c990f4621583d08033007400c80848963029c258440b8bd2102a09ac1351545101e198832f080e194a337c2a3100219ba537c403093a0ef2534ce4512c61ee2533c4fb160214120ecc1d915491cce399880a8f733a7c3dc4a63955223fc4b6859694bb271423a49d793ae2aaa52cc2a10905261633a85a88f7338ec30d82e11309036606c83d50ccd02060fd80330101070e0e184fa8f1b2aac35689d68b670db42d941a383461ee2262c78d0989295e0328049047d014e0368053047d0fd616c83a487db393c1f683f491770b341d2473580c21f8a35ecaa50e6a1eba228c6890d7a17d422845b1967e22ea02bc48103f6015c2d8403383f600cc1684251872609440a04a558d362704074454b8ae62d7c2a5473b8e76294e57e81f487671ff42dc83b30bf6192c33a4a5187b60ea2527c18f05a129360dc82e6949714443344a49858a0a02043c08b010d2916551843f02611a064428680862b391c31581a90c66148418a845706ba28fe7638eb910a221d451ec4671cad12262448aa88023005c008836b0b120f1a28aca3d0a2928ee3be84fc92db130c3414965888610dc4c844778ae211da378c96512da2afa2e4c83d0b9117e655089a50de10f2e17b886107950f3622189bb0799118604885f90b2d00de1518460805f00dc017813080fb01cc03e87c2946f2a9c0d5852d05da13e4553863b0516060c41247a780c22392284c5710a110936100824c84ab14d418c87a6849b06040fd40218042093412a8abc94671df428045cd954e06ac29a85cc83db1b8c0f6828c919b23345594a31954e14d402f855c89a321e4268406b80d6013c1e6484190820e9a4f7c523154e336467089ee803f007c00c809f07c60f32517caa10ca226841d94a2d85121a64355437186e20bcc2ed413d87b6027c09e80c0927319444d68938811b01840464a2b8626148c67089690b81163655882f30b191fd617987f4944f3b1c3b0c35d0ec10cfe0d58513067d28962ff8a390f01288e55381fb097218ea0cecaaf155207b40ce4a218356149c28684fe92f337a43a28978943f23e44474a17821217ec25f4a159a4a13020f0c1e11549040e081810703b5284e5518c510e0214c2508c52d0a0527ce6ea840a8ec311b422b83328cf70dcc2c285d4841f217433d408599d633b45538761041d01ee042807b047d27ae0c085488c730dbc31c49c9879a110c47249b38886155a2e6c20500ae120221dc861138e23920cbceb308762ac20cac195032e1732253c4a7155d249651c846a919b161c1f8449789321ef203fc07f092d218e4868924811b0234168483b900626ca39dc22f13e51bf606280348c9306044f540138026005c4e4459b94da166a2d8c1810515168e0d5863b03fd142602d828089e7243450544898c921422206c7fb0e82168a1c2cab3081a14d455482c10b1213cc19583250ca60e241b589c5030e08a428185b10ac20e14244877d10c513ce55985350f7613ec0dc84f28abb0a8c2ae43c187822aa230fc77d0a09129e53284a68bb32aa439d85a303e21762046c08d03f1129e5578a3910c510f62c5843c881b103455943038aea0614181414d9546129c0a645c59562063441d420f841e0a2a246c1ab1199103620685c50656029424681b906d6194a246c65309420dac246861e8b8b2aa45578a651472218c16044878dfa1712206c53515520b641608a110a0a121c27d81bf03720dac34143fb83760fec33c40cf819e10642064a11955e273c53287410e05283e15183e8941b06ac4664a0b937a1a6c2ab4a09837a13ea501c77d0a09187e114816c86eb0dd430f49c5837e2712041c07b010620924f9c18f05a127c6151823c93df1d6c4f6c31712d12736551805f054627324f5c20f0f851ec63d88ec08e7b2abc39e8a1b0b5127a624c86f4853b28e414e49e38b022af23c8cab10b0a1e4214ecb73122e0acc24c829c8607285450b830293bb160421e48fd835623f24ecca65095d08f62c3818d047923262c388c8838b161c0e249d78ff623fc2da49d19a3221b44a442ab8a360aaa3adc5410eb6241a230caa3027a11824e7ca3d0a091ca63a38728939b2a8c21f870a939706f427d49c98a6a1eec27d89c583720a024e1caa301922a8c15180a9086e00c2097c5b516a2166206fcaa301be04ba4dbc7fd13671a342da49879a8223c2499c69f126525e66fa85919c7616424afcaa10d1225e20a6c14d0515108655089ad084125462fd85b88fdb2a8461d87ec91133a7c71d8e450c56261a42dce0b0c491a2e091831318a2107461d45919baa14bc6ee8e0b0c4a25422b2c77d0a3611ae42588b688431a2c159440b9bd214bc2f643fb96aa16621c7c31f121d0cfe19784fc862b0cfc18a427b8c6638bc3168e4710b509c61158229111109ae11385d684bb257c554424b89861a0a0cfc88509f9067639f8594832704ec45e40d584ba2a9c43c852d1562267c4258aa51552)) (q (ReplayFast.packedGroup 6 0x1624310453d8a7a2772310c37309b118464018aa68b832abc30f8a670e461c0a172ca5907d902c65538ab106360f9c058805085331bc4726426d82422ad2092c6110c4221c46fa403f807e313c091826d12c2170201fc03f18a2048c13689610b8100fe47482cb15360a641f082251a9625245548d11161204945588aa5154e0b2c4b082a315363464189886d187206ac01f8225154e06ac6888d190546017c29a8b00807f0b9401f8059110a2c040fe8363040a150c306843b1382239417b863f150d0b9632388a313822a940928ab115522a9c0d582cb15362b4403080550516150c172888511f20ef2172c2e509f52b465528125156208945848aa9154e06ac6a589491a220b2c68c886d15360a8c58081fd06c6081431d85430c1a0b9444280a70876176c1f148e985961702177c535126d004621f80a905de0042172c3631612049455880b310f210ea059c2e511b602cc2ed4125954a04940d58aa68a4b0c4c29241259552049427d852d154d1a2e0c68ad0824b2c4c092812318a20c4c61d822515561ff450789c1110a161c11389a50d8a1a2c4df8a7d06e62a04474836d0ba6139c32583bb0e7e2c5e3f38aae91d323a403088b0962b146c5154b1384da25842e04b0f8b0a047c2ed470f863a0c84323412d87061c3a092cb13155208a4115858706c62a940918c51154e0b2c409818d05462b2c092836300b2204a092ca9b00be04b40928d371a721cac1f087d90f82288c4e38b0f09f52c4e13689610b812c460148646961f22144d847cb8f960baa586c68d1376050a585c3bb128a1de2409caa7031a204a4a7c69f0c4637d422e894e960f2abc4228a190b3d2a6e69282251a22352c4e845fb943e23e42fd8a9a960b21ac56b43b389560eca581cce112d12c061688d4b129221b6692823310d92bfe71d889095f70acc1b04af792de08946a5486d9a6e21b22cfc59f155d17062e08949044a352a57ac11f10612bce18e82c495e30d8c3904aef880e1ada381c703155d2bb6559864707012bae6988d4492e337a429789708f1f2acc1b9878e95d32acc112874695cf221423a4ae581d62aa43fe88ff0c8a1cfc2cb4ae38e7e1f22200c8b5080122466ea869f11212b864d08adf8ca21b0256ec80715660dca2ceca7d0b3929a67138e3b1baa14bc6ee8e0b1be2242453448919d3e37a42978df50c46224247ec535063223f2181c303154506ce0d98ab295b72acc2c280f094e32acc4038b2501e1200e0c082010ea907660ba81d88c7b200c55488ff0e8219142cb4263830e18f40e381fa847b0e0455941c58c1a29c2040c263156616240784051831a00cc0e2823d00a2020256cc06107d12b1e3fe8ac695a32b445534ad7934a22aa2f3c5e715492b564ce8abe95a7054c4774ad18a720b42567caa50bfe16923a3cab30b0e03c21c6c38d15650b8e16482e2869b1d1c1a6478584121e145524a89851212645444acd908a0a32565c06106c60b422cfc59f16b616a24c7c99116ea263a3c0c7410f0115664d2855895931df4370457f8afe2a8a527ca4f01c5224670588908de31bc472740af853202ba2a1c2990a861d0a420c3e310812b1e3258696958b192c1464ac3954a1ab43d7ca390e821eba560c89f113a168255ec6450b75015e489805695772a943ae86bc8d2b191434a441190f210422f3c5ff0b410ad60658d110bca0c4c3ad85c11552179c15a83e10e8600140424ab994721652244caa90ff6122255bc87510e6065e1ad8196956b03ac0768aad910226ec47241cf854606343e141b7836e073a390ca670e4213ea54fc56f0ea12a7650e880a94a3023c5284a9b96c622e20e7c1cf09cd1d263a48ab095331d044024a9786261a2c4d28c3a8bd737c44b185eb1bfd2a566928d2c951f0f845474a93910a0c7c3f54a279d7218d4513426791ca099c4764a91954e06fc02c88b08ab312644c843d386e60f8c1e941b38b0a1562021c1b30642010a0c2caa30d3627040c249258bee2492243c515090d2a3e3a1800305320a2a546c0eb09321aaa49bc57109f51d5655381fb15b207f2034caab044e24dc097404f809e01a411f44018eaa10040424183844e0b72040c08103060a2a545c77d06c6140a4efc77d09411cde4ef8736951321ac41d4a8786e6176a542c58506e60bb2541c331007d2a0626185d494f7221423a4a7981220aea53bcb63117929d62898a1094e7149c2998abc94e323e41de4a5f9d6227e4759446b933e11aa51fc37912d92336559856f1199216674f8e470c5628f442c49019c5e18b6723862b035218cc51f862c8bd7258c2f589011bf91d7e2338e528d571d7c3554a4785ea10fc1e94a35872e292a035caa30b1202a415184cb026201ac1454a2d829203024dfc68d14fe26fc0a14805954a1ab42d047bb86561eea2cec9ad14be28d4402859c945714b4281477580c21dd24f1c2a300be07fa3cfcaa70a5a1e7a2d8c5b1117d15f62be89e2942f190432d8582941f08a411585708c9b19fc32689ad0dde26de2ff88030d8126c61dd83bc86170c2c67581270fd233146618b0519d91d8e5538aa5035a1d8a37bc58f14e10c1e550804d060d015e02b8aa6895f126451643c187822a920a6c6f702990d062578aae856b0d0415a491192222a821a0c3411455264e0828a168bb3176455248b1941e2a9a01bc0371545) (q (ReplayFast.packedGroup 6 0x1f62136c12104da2394221836b0fe907d651c86ab0bee1cd454c419985e60d94553819907ba1fbc3ec844308820fdc48981f4833321e41e685db112623bc543891d086e160c4ab88ab0332227444b854b0e3d07d603081f48fdf26ec48e89568f6b26ec48e898c8f5314b4553478790a221cc2b1475b95660dcc587856d0ba91a06442831913762a1a2d1c5ff134a22e21c5c52d0b4501fe24f807f0fe109c6443827107161a02083caa71566041c47e8aa519861d6c0918c4f008221b418c853514962abc51c87410ff6004c043828112da0bc44e58703115a1682091c123120e336449a475b820e23f466187e915ba352c2f28d110e8b180442647338bc6179430287d1160118863108aa68e47275452746ef9c1a242236fce0d1229189670686248daf382c48a41258e8a0492357c7451bed1a7e34f81248cff350c47846559a862522185c30b1a3918f61858d1e80170c2c0054127824e34722f2c1271a3d178e093800a8197032c2f14593819617922a0c0cb1a350c4e18985408a470c4c291412382461502131c263154d15d651c859280a301445534487890e2aba1fdc1c107f50b7616e8ab28ae703ac31e451190562aaa21ac511086914564ea873289771c8c55343818f0e2a9a07cc0f915c90dbe1c08ab285d30dbc17441cf839e2a9a24bcac7154111e6530884680d3089403443e181da2a321abc47915450d36559858904560e241f8429f86c60d5a095c061045e04ac2ba427589762a82124c9d50699083e43b820e822704140894107820e33641854107820e2b746a582491a223462124cad31a3e238429b896e820f0b2c55387fb020e0a7c5aa8249020e0a7c0d58b151562125c628812313dd0926661875b02460c4c1248c51187627742ff851512fa27745aa83e104e91456558852d149a0b9c0de87ef0b56294a24bcb5507c227bc1898249187627744be8275938221e43f38aaf0e8228e44b6870304ea2c621f0cc4f024627ba14fc9ef1566048c4018c4e84eb05dc30686c9136e192c32287e7155e28e433e86e08493048c1898c5118762694234410795ba041c61d831313de352c0838c3b0626148c0938ad31a3e23843e8896e8423352c1898523024e27bc56988e112de24a41f0410784221a344d28411092e330c3f48127042209245598c5102461d6c5698d1f1546031c3468aa703760a7c3e8834915ee09d40838143088604d224bc2491566125c10889a50d1a104224bc87b154510ae4358a0a84232a9c2158249154a0844559442b863e10ac28a8669154d10ae24b8aa30cfe0c7c55987fd085609242b985110caa06ec5534655863e13f22b9c497154619fc1248ab3063e26943fe8aaf0e820de432a82491a220c7c5578741092e313c09185ff0ffa19142b9867d0f6a205a32ac9b713261bbc32a87fd13a61ed440b8a628cab25b4370442b95621abc32a842a8b271d0433a884b14ca27d22b9c523024e002c68e860515660de45578741154e27bc2b987d1059e0d2457b85928d9721f448d883a8ae7084454c4497871e2aca20cc8790f510926346824887231f444b74249956609246a5839119b20c2a1c8cad31625092620c82cb0ffa27bc0918c4f092e1b2c36b82490f2a1b7c1c78558849315cc356824907222a5a36bc6cb0ffa16d42db875d0dbe0e442ac449793de048c62787fd092e1e5c3ca88231526243a24bc5b7092e1b5c38344978ffa16d42db88b50eba1b7c24b441998a2048c4f7439188320e4418f86b68d971ff43cb816b0b6e1b2c4d289b690571a244154b1991360ef254ccaa50ff62a62494ccd9154e2a8c628870112512bbe66c830b05962b4c6a588e115de25ba41bc437106d2136302884c96272384577896e960325bc470484d909a2382577cd1f0fa122d6627812313dd150e091852287c3347c68d853680330f8400c88b50a852b4e0058d1f0c0906d65518c510e0206d203bc7bb11ed00c655180c9086e162405486c500ee00c253bc6e7154529066f48df10de5090e1218aa49187100c55f8a4111dd1cee553822f031e1cea454c88d1152128a35ac0910d69151e1dd8a77161510d63be8513118610d2196c5330659118e30b854685d3105c577405580aa118a011c02305d1270e1c189c294a70e5c334449d880612744774297845e0a5c35f4895910a0c7c4ca4217954e085c39844e5954e0a5c11281bb09c914e65538539031a2254151805f14a51cc655382a30e612b464de84a28e5738ec17045999d3e21442b188731cbe28fa260c59916aa15e2057c5e909821cac057475f9c4e185c3af4a8795a6239252cc1bd07d121a64348ab0944f2acc1c185d48fff2aa42e885970ffe0db24eec3731565258600b800f15d92256553805f0a72204a178cab105e22252491c83d051123a60d58a2a8e67286c39945639d3e3a942b14469938211a2460c31f0a0d228e550864b07e51e1e02f84448ce32a84346867089771e1c25d46a5955e1ce4352486d8a6a29341b24817954a03bc0758a390bee2012272caa7156214b40584113822623021e9caa910121392168ca5305a10ba600e82e907a5166e521881714fe166a036c851144d0196036806507550a9e153832c909b1f444b74803880e243a391c1ab10990d5e030835707ed0b7632382dc8d030c7c34046f18886270449144bd8a5a0bcc25e46219006) (ReplayFast.packedGroup 6 0x2a1a32ecd4b154e2a943a782cb12b22a541cc43a7875a20c41d38aa1012226d43fe85ba8b5b375429485ad0dde240232bc443138226ec41684ca8cab14d453346398ffa2b7a312c56f0d05187e144886b10be20822fbcab9155d179e4d2869704ea17d44358645135505ee5538a9102f5003e007864702d910664d284188bc317a400c851c8bb7256c31c44639232175a03ac4630ebd01ce03a807303bd16f60e08aa68a5738ec30444ef90b6131431244d392621bbc262c8711be112a624c87690511103634487fd11a90b1e0ba8741155e15bc16343e5954a28e42f343df8c3a11d21d0c5bd15610c4e189890719b21492168c2d1154d0e6668886551a4a254a1c3c80d1315076614381d886b3130c26943018bfa131202bc057154d09b64b483170245070e22d876f0f35015e1ed83d700ad05ce4a983170b2505a655182a30bc102de31d83df07ca1cba051c02d155101ee554802d805a2a9c05b8aa7014601ec016852d02d205cc14884a8816f2aac374407b956601ec1c380a3002a19f41478ab3015605ec553407b83862acc2c3807b044a175a03dcaab13a627544fe8a011566005c33e828f00f60054440826d005a0c0455a80b7154d0c0600b828f04da1fd42218aa7016e23920e1c67d002a028c0558398816f14b40c682a300c21f8c1d0402d80f6070c72f80a31d9e02dc5748aab005a2aa420684ef06b20c0433e440d956600b41b9888500f6005405180ab140227f420680a3016e00b40e1807b1cbe3b3c180440d8cfa0e643fa84430f4e22c21ccc28f156605ec55343018a5e05a40b9829115660dcc688860108ce38ec5748d4b1556161c7138de91df21d1c3c784590b063a7c1cb8cc5007e37543f48ddd024e37c43028963086638bc395862310e6117431381a90ac6214443a8e571c8e24c4482896f05960aba016c88500f6005450089fd1376239403088b115d22aac1808a7d00f62aa453f89fd110a28044dd88ef15661d1c114836d044e2a1c05184ef005a0d944b683590cfa05a432e85d10e7e1c7a1acc9d301d60a744748aa68603280403d89fd110a26ec472806113a627545748aab1072005405180ab15662aa455388b113e2089c26440b7956602dc18e8321002a028c0558aa702f7191c4f8416f8a5a293205bc88500f6070c05180ab156628044fe899f0b0a0dcc05b8925154a05bc1e683990cf505be4728121154e159447440b78156275433e82b302de26541e683990ba901ee0bd8015014602ac5598aa705ea10fc2c3852b00be1eec4f882a3119208a4507807b02620dac1ac80b7148d05ee0bd80a3002a1b4c2958ab313aa274c5338721154a2a9c25780130f761984180417b864a0cac559837305b90056559817b002a283c56d401582f614ac00a867d01461034555816902e60a4455384a99566161452e8a67070e160c552417b9546103400a867d1402028c4e989d50d3227f42548aa3038627045008885154e2acc4e989d50d32028c00a867d02f626544fe87ab0b0a196c2068aab02d205cc1b9878f0baa160c55484c3154a23a43be826f112e152a254caa7138205cc555852d15520fdc368867909f5005655189c1002a005c559828f0c8e2b6a00acaa3095200541478ab306d6194a282c0eb11021e72254c9fd081a2aac50085f7051e0a0407589d3155221fc14e8a67064a1e72206c80715660dca0e1c1c306620cbc576429d954a28e414e41c38386057c55341c3881a070c2548aa50146176c0b4817315660e0c2c1440d881a2aaa0e1caa515660e0c55989cf0a0a028c2ed816902e60a442c28a270b062aa4261848b15561d0430f81c28bb7176c2968aa68bb7299c2ed461f85b21c0a2edc5db15562aa455287410cfa1fec40b45f78a5a2a9a2edc6e9154d160e2ea8aa909861d0441a453985e62bb2206cab3044a0dba1d0ca990c3d0e562068aa486030dac3fc42af8bca1f420b5c2af12d6259c14640a381462a8c3d48ab313aa274c34c816b0b0a0e544ee8885156628040518aa302d6274c4ea8699138227f40d9822715520c0433e860f141e23921caca670a0a13ec552877d072a06cc2ea82271552130c24583010e8219f4381828f05b2195c3294395870e0e244e28aa682d7160c0518c4f0a86178c55983730b0a344409386050baa130c554878f1d3e2b6c11384671c4e2a8c1ca89c11cbe1ea47678ef9140227f45538cd915d216ac22c8d4b0742221450783970f5623946f48a871baa183c29788f3086619f4311874308ba14e426187fb0e8228e41b3870302d6225c2514539954a331401f82cb0e9e24d46ee87d11be225bc6928963120a254c36f8e2f0bd218a47238a3d13e606a429c458395d22aaa29cc8750ebe1e1a1d0ca5d0b820b6432b43958f522acc1bc83a10d8a299c5528aa915660de43a087e712da1ea427d89cf154e06fc16e870305b2250a0e1c9430385028e55980a315560894559858501e10a9e22082a68147028c3738aa6853b17dc54c41f59096267c45f419990960a72051cab315522a9c151818d152208a411589d313aa20e43d48a0113fa21e40fa8ab31522191c55482290456161c11389d313aa20e43d48a0113fe27f41b2896d08a62acc54883650b0e17542b68a9106ca2a9c151818d0b0e02a40cc80a3072a291a0fac67d03ea2a943f1853900c2239455a84430152))))) (q (q (q (ReplayFast.packedGroup 6 0x237412b8102813f06ac346822f00c21f0c23983c3031e2ac41b189bb10c216fc4a68a6d12aa1c1c04f81290cfa062436a88951215027e213880680e301f434687fd00c20b6c0d5807d04361a343fe80710126130c04f8129028e02441b381750ed60aaa0a3c09f025201c4049856f098618fc10082050136146c0d5807d04361a3411787fd00c223741d5825705b209dc08186450f46051c00442db934a03cc34184c30ade2abc10c863f07560b6416d8129067206ac11783e886732ac40a2864b0c8a1e8c15e42db884e201a15ec67d101619d40a9887911790516094856f155e0d9c360876b0e72053c3638763061214fc3b340c7934a1a34117806107de1b043638aa3028a031c09c4219955e1ff44d281ab0d1a08bc0308473156221e4158864b0c8a1e8c2a382191016162433e8129081a175a158c1eb0d82066c2a342ab850a16ec1cd899d029e1b1c0cd84090612001430a863b088e018c38b4285821620a213cc201040a2a8c28f806a80132ac433e80090b8d051e0d583e8820709dc3fe8367073605d43b581030142030204fc427100d002614d86750c1a2a8c04f813d028e16e446780090da909de3638a2d013e2a8a049c63f00fa086c34687fd07520eb43ac809105a616ec1cd863b133a053c363819b02921c5c56e871d084e13dc094830880e309dc1428129035608bc03083c306c611cc55887c3031e026c28d807d0d1a1ff41d380710986042432586450f4619f40498363031e04a4558867d098606ac11787fd00c225cc2aa83e3000607b4405409385860b6409b87c902a618345518589015221e44624071874e0a1409481ab045e01841e1836308e62ac43e1818f013601f41d283a911760b64038864b0c8a1e9433e8973026e0a340018555108101c609481ab045e01842398ab10f86146c3fe80710a361dac40883390d7501c62cb8a5b01261aec33e856106420a440384093825206ac11780610786149c29983630f86063c239851b0d1a1ff413c8129045e018434687fd01261f0c0d5855508be08cc1f182b702ae0fba13cc11f05620e6c0a786c703360c24434861904f2138c37b42778ffa03ca084c12906ce05d43b5873904ee078434b81090d8e0c2426a87650ec501c603882808127086c04982830b760e6c4ce814f0d8e066c38b830909ee1c72142c427100d09de0ba874116b6078434b822d829e1022071c9d501c5079646a845e82db2754237409b8ffa2abc07983a680fb2acc03e809b0ffa03cc06a8aaf0d1a08bc03081ab02da18fc1d484c3134a1ff415d864b0c8a139c39f87390932151a0ecc1ab088905b63e184730786063c558836308322184080c94d0b7d0356346856f08920ee44dd8a270285026e55987fd020218fc34680d505ae2abc2e884c3035601f403082bb09ce191439c809b025221ac144817d09da2ac204dc7fd020218fc34680d505ae2abc16985d10986139c0ba839d0c760b3403084270102010c116816d013505f611783e8820301f455981ab045e018422289bb08e62ac443083c306c61f0c0c7868d0ffa0b6c2df894d12aa1554383817d025219f40c48973143604020bec427100d040615d80910c960a340018a871082220426181a109cd01f603e8ab281e72694346822f00c202441f786c101e60404363813880fb01f40ec87fd02fa2abc13b863f03c909de03e81d9035a08bc030887907860d8c2398ab10f86063c0be8aaf134a04a434687fd0576192c32285470cfa1cfc50d847109ce113c2c784c311b2289c4c841e5934a0aec048864b0c8a0ea426184e703421cfc24c854682fb01f44d281d9035a1a343fe856f05aa05f43fe863f0cca0af20bec51302fa02442e783ef02ea1dac0f0417d90f215bc1d282d9117a232c429899080fb2acc030822f03b204a434686b515621ba428d87d71a9606b471d8d3908ce389c66c87fd1a220aec18580910c9619141d3867d1d3e0aac030822f03b204a434686b50dd21ff415d864501220e9c325851b035a0f6431f87c3088a0f0c0c783630a66149c37788bb07460b6413b8003029e18341f18aa300fa05f44d285b90096209c0f2828511d509de558867d12e60e8414686750b1e09e439f8137089e16bc2d48a2714b6298446988d9043a09dc56a8990855703541d482d905a6130c27383d3026e06841658aef0fa234644b78a9506d2049422e86270d1218ec44082ab15623be425984a51d62146c0d68e3b08ce389c6f481b11262391472b833b0c661cd41b1870a8e6b2ac42528eb11182397c43a88511d723b1c76787608e17162405083bb11891a260ba8129156219f403087c3088a0f0c0c783630f92053c3b581a103c20a2444085b909da25ec34446ef82522ac415d86450cfa192c261856d09ce0f4c08f817503421cfc00381e1051222043e4885d029e2a1c22785b904fe1b52374c7fd05b62aca35ac1ad045e0fa22e8ca790751147e2208431119d026e021809b05010e9e16b856f07490b6e557851f05ae15bc16d86b507490af63bf83ee83b3109c40340d58ffa0e9c16184c30ba501565548a6505760af40ec85d0803b0354173401b803a006c551839301920152369c0f90cf91aae0a28ae08d3334b41cc406d9c8a18a472b81a910ea01b230bcaa3086e1c2a1a5c61700ea39641aa833b00d9065e72c8e5306960d540cb468990ba) (ReplayFast.packedGroup 6 0x1a343fe88791a4a026c468853d119e0aa404b85b113bd026e43c852f045e06ac1f48ab11baa33640058ab31a220c2c30284330ad215b42b784c30c7e08241018205134a3be476784671c4e37a4311845d013629cc1548097143e1bd43c582cb0fa234644b78905126234b4314836914d221844dd88ef06da0aec273864b0e7e1a4204dc8790a5e08bc1f48ab31a2215bc74f8dd5134a1cec1688ab1094a3ac4559858919b20c2c77c8ecf08ce389c005850301e213ec0e882390466101c16583cd079634dc72f89951a3216fc175894d1c75025e26182d916c60b0c1b381eb0ba6279c585821b06da1efc1564089800a2acc341856f045e1f6c6a58047009201f40d587d501122b2a049c7bb0ca50226117806107d22ac41b18723094a3ac46888e9f134a14bc43c88df11c637a41b18ab30b1233641858dd51df23b3c2338e270d1a002c28180f109f62a2c0e88233080e11441658d371cbe265468c82eb10d638ea03fcab30b0a175203ec7e7155d01267138061045e00140ec8de90a5e011c6ea87db1a9633640058ab30d06344418586050866188c22e87d5035607f40c78473156215bc55780e3098621e41e18363134a3be47678a7d14fe119c3a7868d0ffa162407882331a4a34dc575896f120a24c4314807d0d8e1b6c02482bb136e0db401f88ef10c229a203ecaaf10f237a455889a5045e31442a18ce112d22a6c5348861137616fc477894d14d626542018617043e179a024c60f0c1a01ca023cab30b12175c021c229045600ee1cb890a80130c7432940059566010c3fe868d00760124004813b0242130c1008047155e079c1b189a5045e018429685350a662ac443c807d10f216240f3822f073a295c31d80050cae236c197899080fb01f43258073036e0a341dd88570e3609e203ec5890ad215b41b382bb0e7218fc101820700fa18ec05686571322266443583d080fb028412b804f0181010e3fe868d007608040238aaf0092079c31f89a5001204ec02183a9075a18ec16480058b120014048822f00c221e432b8991080e176c55186c70d2e196415d8647048d00ee0248363007a002401d85ff134a04ec30181210d1a08bc030847303fa063c34184c30ade21e403985270ade2abc2b4856d09861ff41b3838703d605d43be84e903c61de40878903050603ec53980e50f121072039caaf1562192c32286750cfa2b8c405406f903a177a021c3db00860ea2024c22f00c200f41e1806f0c760122037c22f00c200f41e1863f0d1a16240508063080e299a031c3cd028501262c4868d0cae050c2038a6680870244117806114a2012403186970d8e010a023c63f040a2694117806108921dfc2b78a9f05aa1a5c31d86c702920124021caa3026221e44b2403d835a00f201dc03b045e2acc02382d30c76010c0f3851b0b120914114822b072e1aea021c03b008e0b4c31d863f15fa08bc03082d10086130c1d480890a36061c1cb8500808700ec02382d30c760a6c004813b0c7e2acc0218aaf15fa01bc558867505b2048403986450cfa22cc2cf4073845e0184168851b0ffa174c12b8589030e0284120822b072e141a037c22f00c20fa2023c03b0c7e2acc57e800902761a3411787fd075a0eac16184c306ce05d43b88285008e079c0378005120501be037863a808f2bf43fe83670ee205d4142868d045e018402382d080df162452b40478986146c57e8187008e02241cb8506808f18ec002822d1221010e16b856f075900f60d3842680772acc117806103560f0c29383630f86063c0ec8de908e6146c004860308ce389c3a7868d19b21ff402180911df201f43eb876d1a9633141658aef00e620440ef81dd131618f41b38d110b9e01bc08587d1043630e44b785250cba04940d8845d0076027c6928e3b0b12254c31383f1046634dc2f48ddf1482134c3958e45147a0d541ad8093013500ee0488ab1045e018455782d705aa0eb4033849f00fe0f640238347122200ec363819b0272131c01e84e106be025a03ec043012206ac00486030d1a1ff403e84c303c9026e7678598812727844f28853089e23640a14047872e011c2ad407d8a360e1c1638596808708bc03081ab07860d8c2398ab10f86063c0ec8de9001204ec09084671c4e1d3c66c83a7155e3be403e87d70eda352c66282cb15de18f468887d112de010c32586b10c8a19d461c867d0312113c29289731c76231c32e8d250e8637fc09281b112a63b3c22e89310bd2189c7228092808708bc03087c3035611cc28d80090c06048409d81d907860d8c03e876d03be01bc03983a7017216240bc82fd10222abc34687fd0212173c1d488bb069a0fc410d83d705f20a0411c809f078e010c22184050285024e6ef8a410f7101f61d38aaf1562063c0d586030d1a1ff407181e5098601f432586450cea0a2433e815a80fb0e9c28d898b0ee60b1c381836707e900260048ab280e309fc4c8400980fa1a343fe806100e20354038807d04361a343fe80610136027c10282010c7e024c261856f028a04a408180910c8a1e8c16188dd05b2095c13b8009035605f2081c129098618fc10082050a3606ac10d868d0ffa0d9c0ba876b0556040a0a2c427100d035634189a501e603542618aaf043218fc1d582d905b604a40a2864b0c8a1e8c0a382bd15610b6e2138806828f06ac11783e88207)) (q (ReplayFast.packedGroup 6 0x8bc00282270f2a1e5c3e787cd00e604fc1f481bf071a156436d8a7680e70014113836f000a2acc1b987970f2a1d5c3e687cf044e08bc3fe80610ab210bc4d2844311be2a8c2c4844b02d224ec2a489eb07e2195c0a6809b04ea063c2618697024201ca00ccd2d003104de369868e82630c9c32a410b92421022084c9050e1e3752081caaf10962762080c265010216d207bcd251a5a01c433f401986d200641cc40bb9a4a02ea079cddd01850396307837481bf214c51f85a704c207b206ec9590d31031669680c4818f054409d85a4818b254c71383991bba030c2f5800681871abc26940c1955e28e43a08511090a02fe33e883d0b5102ee68887110079027e2ff8abd0f19025e0948aaf135a00bc4258a65061213543b2876301ea03f414a83410c3a28ea044cd251a5a261c33f801900e334444a9403d873200641b4400590f20012003ce2712010016559803d000e0dcc0028aa50ffa01c40de8047162d01c64d286c7154a1a344db86450c961ff42ff80f306e608bc03083e9156201c43f38aaf042a2b0a038caa50bfe1ff41638071155e28e440b8ac30b4a19f441e8151130900f61b980050ffa00f43ea80470fce2aba038ca4b067a0e9a023c097154900f60028aa50d1a1ff4030803d155e1d044d285ff1472205c1f285a50fae0544184853f103a022410e89a5155e1a3402380710bbd022655189650bfe08542428645127616ea023c68d09920dcc1738aa30d1a256c06f896d000215cc242403d86e61f9a003c9a10ca20014552868d000e1b1c4db400795662a8c34689a1005e0014552822f0ffa018437585ff008e04e406480070faa02243468aa50dd62a8c11785ff008e04e406180c5134219444db87fd0079022604b8aae800f1ff432885ff018e1a340448007084d025e3a083e4807b256c1b58a350496025a003c75d0bdd001643c868d000a2684017865119b208bc030803d14fe29f43ed8d4b0356001c36e88150d8e1b6c3688c4f0c7226dc34385430242180c16583e90e6618f43e88ab11d6225bc0358aaf14ca212c33e8725026e027c55782b90565027e49c854f057212a4146400793ba2a8c01e8ab3000a26843288007088625fc3f38aaf1116251c4a0882e80d72acc2c489a113ba06ac77c8ecf0ca21ff413885130ef61bfc2eb824b1baa101c6f4803f0a5e262c482869f1cbe125457d8ddd040a216c71d82b91be2137416f40098b0a28da003caa3007a29fc3468005134200bc11787fd00c2027c01e81ab0a26140c2938533154629fc3468005134200bc3fe8061000e06ac346877b134219443fe828f0bea2b841258009012d001e18480070a7e10c440e806a800f1a344d0802f061214fc40e8ab314fe177c34180070acd027e557809f061202ec5328a7f0d1a268401786510ffa0c24159853f0e7220743d9821b0bbd02ee29f8995103a10dc035409f955e212c5328aa3035619443fe85f512be07dc0238a2b02722ac407d80f7094e076c0ba8596812f137c204403d800a1944044803d0d1a025c36d87bd01d2101c159877b05722aba04bc68d000a2684017865101120c2429f881d154625943fe8061012e027c01e8513080e13f204fc09f155e0ae4159409f933209fc03540978d1a00144d0802f0ca20224184853f103a2a8c4b287fd00c2264413f806a81131ff409485f5018e109a035c5df1276087c517404793421a343fe86ab0ce100be0a7813b0c7100160028373156500160028047082a103c1fc802f0406081c1178ab30afa2acc19688cf144d011e43c80471cbe00bc57e8005136a1d3c3468cd9045e01840448a7f14fa1f543ed8ecf1a96025c558806b0dba1b1c36d86d1189e26542a187e719c22abc4b4809f129624fc030860f10d61c8c12483630a6a09bc477864b0b65027e66c8ab30b12344418587450c7e080410284671c4e38ec04f84bb09b214f441980bb119e08e422f406b800a00bc04480970fb6352c023806100d6030405d80bf02d103060608aa3156611041e288cf0ba901ae6ea8cd900161d3c628854319c225a431e8605086601845518ecf1566397c100820500d638ec21f8ef908ce389c3f3839111210356386849681832acc1178589065a233c34140b98e82289204fcef90fa21f9c4b78890812f2bf4117806107d10226559802f0402081400289b50d1a01844c7899108861b6c0354047805e001419e834515fa13f2017c005005e1ff434689b5082e0ffc1fc8061045e06ac23983c306c61f0c0c7809e805f0224030822f03b206ac1e183630f86063c2398005136a1a343fe8e5f137e02e403e8e3b005e29f43ea87db1d9e352c77c8dd510f2119c7138cd900161f9c688830b0c0a10cc448896f0fa20b2c2ff8a390f0210b445c8439043a12741b68096805f1a34030822f035611cc3e1818f07860d8c03e87fd028623642df858f156608bc0a18443136a1044551887903560f0c29385330aaa02a40b4806b1276011c32b814d005e146406e886503b902e655787e6813f2acc04d822f00c21f9c3a586c70c1e1a5c0398a3e8137053c4a8409794b60f4a044c005067a242a03ecab110c2040456b4049937e2ac40a1847911b20ecc2274047845e155420e8991154602a42a283cd07c6052c08f4005811208bc00281ab00c22acc34187db1a96011c024807d0c7e08244d28a7d14fe) (q (ReplayFast.packedGroup 6 0x257c37588490abe148c5528cc50bc61d3c18985e50c0a03843db841116861b2453e8afb189e0c8c3ca85410a6e01cc1a4806b155e154c06f40e1804626b42af86eb12be30e443189bf1cbe14bc0178eb1156200143fe8aa301c204dc113844a826f148c2f18cc5062617943028aa503561d3c77c8ecf0dfe05c46f48d11028a34643e88dd50c16188c06a8d4b0b6e15e44b78a7d08ca3364184852509aa11ec3b283990ec625e415c8ea081c3257c43189bf0ca21ff4557859d0aa6037c2108afb128e110c4d440df955e275435240d5900e277204dc8371545008e559868d004501f677c800680c7269443c81ac8047008c1b986d88093192c35382ba8047026c5a1860f0092008c3fe822d155e08641b98ab1000a21e42038063100e19f44b683fd0b6e03e44c48a1704dd018e024840701363364005860d004637a43fe822d155e0864558852f08ce389c0318dd51d9e3be403e8d1105960c2c3e886050c16188c22e80d515ee00fc48280f30c5229a434a80de81ab0dcc2c485d680c708b4024809b134a265c1b980628137012401187fd045a2abc10c8373156200140308aa302960ba421b80db02d2035436c896d03ee03843898129155e269443c84071306026c51d81370d2101261b986d906e621e44d28049082229f430789bf045a2abc2c48ab10ffa04ec4e9867d12da175c322857314c61cdc15d8aa513b60db402185b08277012466c89a51a220c2c77c8ecf0c1a104472f80231bd22ac41168aaf094a3a7c29784671c4e3ac403e82cb0fa204ec3f28d4b0e8a25bc311845d027a00fc0d889310c52001c0d489630e2a37c443a8ddd1cae37547228e3b0d2a066a09ec58901e104ee1b980050ffa15e4403409388f60e6203ec9a5155e0dcc2ff8a39160e07f4082896c80c718343fe8aaf04322ac40308aa5040e17fc51c83c9160e07f40e582130e7a113411d82bb0c8a2b0a024c3730db201f41b9822d0ffa2abc7678c510a86397c011858908ce389c558800519b2338413685e50092275440385d71df2352c2bc8d1100861d1409487d1160a2bdc57f404998a2150c2f18cd919c209b42f2860500fa1d3c1168ecf15460a8c0548023009234443e88d19012608b4557858906e6018c322858280c708b4557837310f226943fe8005027a08b45578741154602a4151807d00921ff42c48373000a018c00287e50275018e2bc86ad059e0fc41a68063121504f610a86ad100e15e2049ccc5126a11ec0398349012631442a18cd919c209b41b98aa301520a8c03e80491a2234642f287d11df229f42f186050e9e08b45578ecf1cbe008c6f48ab1094a3a7c2978e271d62001456b891d033634946ea860b0c46117409e8aaf036e21e44df8a39033a168a09eccc5126a03dc06288071a95024e713852f1bd2188c22e8ef90e9e397c74f8467000a38ec31381a90e2a21d472b8e45126206c41cc8d4b0fca04ea031c229072d01264d2822d155e16241b980610286018c46f86f10c7e0774024407d86e608b43fe8aaf18a2150c4d285891562330c0238123025233642f2893500fa089c3cb809307e2096c0f240938fbe1f74182407d8ffa08b45578047154a1d740948b051c763b3c72f80231bd23a7c29784671c4e001403e87e51df2352c68887d10e8a25bc311845d0c4e06a438a88751cae391449880bb036101f655286bf044a04f2011c7fd045a2abc10c853500460c9c27d4023934a397c3fe822d155e086455884a51d3e16241b98e271d62018429a8ef91d9e344430080230c1a3364240830b040e18fc10286050e9e056c47e878b198a0b2c6ea87d11a32182c04988e30546213c119807c8127313c49a80931a96080a049c47b00e60da434f8ddd08ba1abc2d685e91a4a254a011c53511c61ff41168aaf043216241b9806115462734054843f05462914011814d046601f40088092829b2a9443281f3029908ce030818f097508b61b9856f0d05052e55184370295087e5578ac313a6079210cc5bd0356011a0d6c1a716c606b20adc53502b61282103caaf15621ff455285ff14721d0456780c70f0a07f44228a1912da16520fec7fd03f9080e1b9880683fb2b1425f41f786c60ff42ae861c83cf05c430e877a83cb2a945618741059d02e63fe80b883bf2c1c481864b0dc10776030818f0f85076e1b1853511dd037e4d288790bf6214c51f8a3b01be1b8439c864b0576187c09082b083b3246c10741b790fa246c2e441ad82a6223a0d3c1531289067647a8879155e2acc3a0819d1586269434687fd02fa1ab411084c10102219a0cec4550806296c4054081844a02042bb419b955e1a3456b891b15862c3453e8ab115660dcc4dd887910c226fc3fe82551216066c1b1868111de25b447988a511360db40ce8ac50575066e3fe800507f60b9a0c4ca7d14fe269434683b282fb1ff410a80b98d5a02e20bcc06104121202086c0870a110416082810d0dc1056e03081d1090105464d28aa515862aec41e89e8829f27743f3414b95460a8c3a540dd9a4a03720a4c541062e2562044c543055e01cc3a78aa5198615040444147855e1ccc4b7894e80e301c42f44145949628d418e83210712194a09fc9f70b3d04f62c483730bad04ee3fe858906e6130411285d682731b8c564406592d209b41898085189e30e4032813c80e7256407b400580c2) (ReplayFast.packedGroup 6 0x32e57d866b01ea19ec24581028137299457d8a55133e07d442586c30e7229fc3bb87fe80fb3a7c253803f0b2101264f68312807b0dcc2b7848f0a1e12b42c08af48043397c03e401b9542273409e822501ca314461d8aa10a4606d413685e51a221f4457b8d4b0e8a3464551870100c237a400d8aa51986032c01e812500420124713845d0296026c0108061154204f461d852318a206d413685e5044a352c68887450fa22bdc00d804902962a943a0822904562a8c1138041072e109432383650cc625b41668461076e0eaa04dcdd50a5e37740798df112c638bc77c8ecf013624ec1df8e5f0fce21620a5ce27154a2c245518e3b013624ec1b984671cbe0354037c3730e8208a4115822700820e5c21286470cc625b416683af08c20eaa024c021156237a409e8c5118762a8429181b504da179468887d115ee089c11280e500362a946a58aa30e02346466180cb007a06c43a281250e821fec114822b00c22994244866b0dc61ab466c8d250b2617846ef8a4109de37c436f8ef9009201bc55287410ff629943718a35072e19a43be8167018e1764188406f933e28e41e084d080933b3c71d809b1c8a397c315861b10ea0d6c4448377146a06da010c01b154a1d043fd8aa3054604f4114822b044a2c24113806114b213041f48a91039e27141b2896d09ce1b8c10d8021137621e451c881706021d34184871f0a7e09f403740218a5a0dc415382f3041a082c3ad401b9bd204f411280e518a230ec5508523036a09b42f28d110fa22bdc6a58745045208ac767874f035600ec6ea88790a5e1a7c482885b0092389c49880211376006c55181ab00c222c200dcab11d6212944308ef91a4a03744a98ddd0bd638bc723862b0296397c36281e707fa3a7c543834b003606720a5cef91d9e21641b987e681cb30ec5508cd91425008609e8c5118762a8429181b504da179468887d115ee2a8c11582290076012471382251a961d1458480611c76026c49d837308ce397c218844101aa0dcc151818d11d20bb40a585190a1a0e2c489802081ab3b3c77c84ad11210086047802080932a8409e822b045200ec43c81ab14ca0124558866b133e212c0a980d5121a218c37281e70cea039206ac049156212947588c3b0a46314455081b504da179409e82251a9634443a287d115ee2a8c11582290076375434f81ab0e9e34641518ecf044e018404d893b1cbe110c218844106c2246477c8cd9142611ec1cc89791d3e144c26d8683092615ac39781e103ba05b40cc4049835604f455182a3045208ac030818d11d20f7c0a58879133e074406a804882a7054c0c941b790e627cc29540d5909629940d58a2b01c206dc28987390e050126425899f10f22a940d58ab1061e28ac07080d50091072e0d58ecf061e28ac4f985130ebe3a7c3c341b7909606ac1878a2b01c2035445f88cb15f506be2418783053106b64d18478834f3be4395887308b60ddc3c78562834317943e88af6833f254c3af819d8bd227ca0cdcec11d861ec43d68a290df1006e69b878b046a006a0cbc45d01e618a40d4827a83233be40cb415b85e2191a057cc3b0a4a2a844a980ae829b119c7678ef90f95052e29681ab03fd0396030886301be039404d41478cfa15d20a2c35901a1050e55287fb0e9a1e1439e875d0b4a21ac454413d8b1203c209dc7fb14721d0406841378ff628e43c041298ff628e4356878082431a1423c845482171a843da40e18efa28aa06dc0a30dc10356090899f0ac90346405826103d9018e198865880931c1445b83090b860c1a017c00d0b0e012401782270dce118c4938aa2805f01244d08651001a1a3400287fd00d619e451589bf14f61df40178aaf10960aec2ce836d117d012606d8e3b01aa37a400680970a5a0c6c2c38ecf0d1a397c75980050ffa389c1b9826b08a601ac33c8aaf1baa28ac031852f01a2161c1b984531d3e2abc23380611df201fc0d98ae90ada352c66c83e9116208dc06c8c4f079a150c0248ce10f5a09b40a340db800a00344dd85870a5a1a343fe806101e22ba4113857900d619e4094872114562c144588885134a053c1b9877d035e197c5578a810d1e2c2a06ac00d0b0e025c17a883e805f1a343be87fd134200bc32885130e122a9427a85a3136e232c0858994812f0014006868d06e61614135806b134a19e423a888514561df40d387fd00c2114c55780a312da2c1c370864b057610240c888b106ad01ce458830c80d719e4187400d8d1a0032011c03f1bb900365598023135a00bc558800500d601cc307800d155e025c33588fe812f2ac401189ad005e01cc002806b001a129c5528aaf0c1e018406a87fd04322994328823d0d8a0ae415d865915da000404b82890322177206ac0051562008c03989ad005e01ac00684a7154a1ff4557821914ca19443498097932e08f436281eb147621e417f400d870619443fe867704961b640f58679012e2a940f3833f001a25d204bc9ad0bfe193425f8727108610d40cf407380d60e0c0118ab1000a1ff40308aa30296026c06d86eb154a1b640d581e7012e1c4a035c0230ca200143fe806b0c1e2d0c23e8afb0f2a16244038a810b2e06842bc406b80d6008c32880050ffa018449d844313ba162406a8a810db215e42cb812903422bea035c02310f226fc4d6802f0ca23ac455887fd1872)))) (q (q (ReplayFast.packedGroup 6 0x26946f487fd1c7637542fd890510b6189c6ee8df112c6034c19d8589015629a4170802d01c20d542cc826b03bd02ae557887915421a343fe895f0ca219ac06f80c30b960a2415d85dd06da02ac1e683bc81cb344404940c395421ff432882b90842251a050c467007237a461c852319b2338402485e5154a1d3c662852512b214dc2f186051a9625bc1a4852f0c4606ac71d8dd5120a216c31380a101ba37746f8896301a62a8434685f9007221e44e0842f012e0ef44798743080e34946a58e3b1df2214c74f8d110676254c2f489f30c120d5476784750e29028655089a5007221e43468aa312ca119c71d852f1bd230e42918cd919c201242f28aa50e9e331429289590a6e178c3028d4b12de0d243118dd5120a216c31383730ffa3be406e8589054620bc00f8a3707ba018c5578ecf14d2194415c84210fe5018e1b987e680af1acc537400986e60f3c004403995662a843fe80f5155e08646a58c390a4633646708049055e25bc2c487331a4a03d455780a10e823b3c1c283731c4e14d455087fd00721edc02b8ef9012e28e4688810904aa0c641878cc309fe149428b80bb02720494627845d01ca17846ef80c300c6397c4c483f30bfe083c322880482132abc550868d022a228c2fc87950eba09244ea814280af2a841b9858901ea042412a8057044e1e5c10f83f080af042418c8aa101420dcc29a87fd100219bc40d843d0a2e015c09e8aa082872c1c14641398b120dcc29a82a3109e10f402b40398a6a2a8c02f843f054607cc222816900721362084c0f5155e028429a8aa10d1a04241f988a3134a173432281390bf219d40608795022a12640bc817c827b0fcc1a1834505850476079845d00c50456550868d07e626941f08645124627a2084caa107e628e4322815081eb0dcc3f340a1956630e42918cd919c201242f28aa50e9e331429289590a6e178c3028d4b12de0d2412a8dd50d3e349406e8ddd0d5e13bc07a81151df22a942e68aa10d1a09540d58aaf027217e43c586a90f6e129474f8589134a37547678c3919b23314292874f0ffa0dcc050811d1a22254c2f4892f01a60cec0988e5f0212194415c842108d104e6551843f0546188208ac1ab0dfd044e4dc899b1321042674f8e3b10ea21442b1863510e61d841708ec712c63ae42948eb10a3a1fe462740d39c76186c0698e4481eb38ec313846681cb0cd40b940d38dae131436f406d824a01c422e806c80b3110c37880590fb101c66f481b100e1028605083db106503361e589c8815b377c6f886f2811b34e40898d3680fb2ac4508847f0b8901c62978930807b006c559403580e2377a00dc13d045600d40df801b03562a944e28a390e8208a41b2896d05e201dc38182d909d500d609e801b045208ac177401b827a08a400d82270c1a00f455880350b7a06ac0df8aa514721fec3a0839506ca25b427386e303e219d4146884511ee1652031ce9f1c76119c4bb403580c204f400d860d0c1e2d0c66c803d00fa2ac461d85231a22049c1128d4b19c201243a287d115ee08a411582271542023401a8061027a006c306860f1686336401e808d00fa389c61d85231a22049c1128d4b19c201243a28de90a5e188c22e8ab10fa22bdc114822b1d9e089c550874f00763754482893101ca1b1451f8063082e0de4533866914762884299851901a61fec3a0846103ae075438186e30d06044416c8845051a15a452483ab0c0e0a8405680cd0516055c25a40d386f22a8420b8dd51d3e14bc7138ab1094a3ac466c8de91a2208946a58c3b198a00fc6ee8df112c638bc723862b1df21a0c1a5856913e6057450a86b7189d00d655287fb0e8228e407a86c5147e0de427d84e70e061b8c16c8845051a11340268899111a076c17b8a4901a600d207acaa514721d043fd8ab11d9e089c072837312da139c38186e3108a22b4226828c81cb14bc7138de91baa24144988e9f0c46117455884a51d62397c77c800712c637c46ee803f0e8228e41b9896d0e0621143a18a9a811b0dcc3f3407d956230ec2918d11024e08946a58ce100921d143e88af71bd208a41158aa10a5e188c03e8227146a0e5c046407d9baa24141138ab101ca2a944258a65094a3ac4767807d0456079c1b089190fcd01f607a807d0d8a018c51d86470e06000439c82890cb6177207ac84b14ca19d406f8afb0d8a0ff451d854b10f209ba03ece5f10c63be403e40e594ca1fec3a084890dc6051a046ca65121619a455287fb0e82122433e8138807b006c306813d045208ac5848227031a14b401e85bd035606fc4e28aa50ff61d043a480a314720e541b2896d0dc6139c33a81f113ea2114146403d8a5a063461d8523027a344409382251a96006c66c8ce100921d143e88af71686183c3068de9045208ac76782271542018423a830f14560f7c1f488b103f202340848dd50efa397c1178231054a313c69286130a5e1a6c69b885b153637746f889630dbe03d40658e271c5e391c51e862b10ea0d6c07280d70079039607286a702fe0aec3fd8aa5198a1d3c0578ef903950396051877d160e032c7138e2f1cbe3b3c146873f0f0a3be40d38ced0286072c0e880e481eb1a6c06b8e5f0efa2214296818d1612089c75985c5096211fc3238e9f0056026c77c80071d861eb426784cd0d4e05fc01c841f022a0aea072ccc5015d) (q (ReplayFast.packedGroup 6 0x389c233837305d2344472f81270c0a10cc06a896f0fa209b466c8ce080f72acc2c4822701e101666ee897080232a940d580110a5a0b9c5598011198a1fa42f18aa51a9638ec6ea80b91d3e02fc72f80c100b202fc5528ab3002221e40d580b9155e03842c281f508d60584515807b154a2acc00880b90b0a02ac160407b938203c44ee8683044e026c4e0807b01961f8407689fb13f2141204dc58d0b8a191c147809a8183389c2338adb007e08a41158d111bba049c3028433018206ac23b40c19bd225c4297862308ba189c0d48ecf034e21d4069890512de0b2c3e840bf9566004455281ab070625842d583de817306ac53a40599baa2acc0088cc50fd2178c55280091a9638ec5518c51139a048c6f485e50a5e18142198623017e3a7c0618e5f0192002455280111546030c72f8ab3035602fc55780e11d3e27346628c5102462b9c05482a30b0a352c4cf884b03ea1c1447d8045099e3b3c0608eb300f602e42cf895b0dce27ec4fc822b00b20fda060cab301820dca064ce2708ce2b6c22e803f0c4e37743e881a912e225bc48280d310ea3b3c0d340c3956616140968a830a7102fe55281ab14e90286557802d0c5e012a02ac06107d1012e44b889d0b3d00c616c854c802333143f48aa5009600440048d11024e041c55880a1155e129474f8eb10e9e352c71d803100aa397c76780b7189e048c3e88d1912de018c66c8934816f2acc1b9804112160c743294055954a00444cb4031954a0954008cab31562028455780b9009600c400480111c4e37546628d111d622ac477c89c110f20ef402a8ab110f227041de88f911e61d0c2338e3b1c4e14bc6f48d4b1baa1fa42f181270c0a10cc311845d0c4e0ba462781230fa234644b789051a4a34b41b48ecf14d1015672f88f911e61d0c66287e91a22049c2978de9155e129474f85e31a9638ec165814c807329f40d640119baa00245598aa50096028466287e90e9e352c0088d11189e049c0918745055e34644b7869f0262397c767803919b224d2008c58906e6213c008863f0a6a06ac086818713c5012e0508aaf00622ac45528ab3001202dc28d80bf0172030c557866b13821a6c552804b14ca212c4cf887906c210441de891714fe29f445288f9114e23cc081836d0a960a3415f864f0fbe0152061caa5016e0c7c48540bf816e2a9412a40b9812e00f205bc0a1156200c400480b9017e02dc05c8879006227040508aaf15622acc2528e9f1d6233143f484071cbe0b2c01d83bd11f223cc3a180c2816f29f453f899f10f21a6c4e089dd15661624557884b14ca2a940d585c10db219a451d83fd0a6614640fa854b12ba1c0c137836d02ea0a6c32782bb050e1ff43e281e3007a1ae405b80cc818714bc6f48d4b1baa178c2f286050866188c7678ef91a4a0abc4b789791a222742060c52f1bd2375466287e90bc6179430284330c463be455985d7007e1f444b78978817f02e401880a115622a94557866b133e270434d88791332245c074840713ba2acc2c4884b14ca06ac34185d714760ff438183410e720a3c282864705ee0b141cf40b9956616240508ab1015714d4557884b14ca2acc2e08a0f01e102865598589009100ee04b803c806300245518ab30b12256c5528031008200ec1b5822b0bad00c67678ab101422abc2528e9f001227346a58cc50fd2314409182af12de1ccc0188e5f1d622a943a78ef91baa1a7c4bc80dd19b224d2050cab30b1201265598373095900c65518aa5156600241c180c9086e162409a82a30152027c4e184cb0062060435b8a21047e106c12840198a46338402485310292006204fc58b0659018e77c8e2708ce039403640399df2389c072811c801300e40048ab11566161404f8063044e03c2031c0631561027e5588ab3061e05bc0df836b0b1a0b72031cab315420fcc45189a50bfe21e432283730f1e01fc55784c30a8e0f4c0f8817c8073352c0048039155e3a7c160852f1872148c2f18cc5062617943028ab115662a940d58b151baa10cc6f4862315422694070868d10f2059423a8ecf1df23acc04f80091566018c558409f95461aa423e87ad036600fc0d08979080e397a031c58d003900e655281ab00122ac453a40099566002401c80631542025c1f98aa10c8a192c557868d10ce28e41f0809f0cfa03f43ca875d160e1ca40b180b8813f2abc3a08aa10d1a28e41f08189017e0a22031c3730fcd00e60048063155e1d0401c8aa10d1a0fcc4338879035a19140508aa107e619145578a3910f22694451868d0ffa025c1f0809f0cfa19cc42e8223130223b439e83ba814310bc4df8aa30956030411387a10dce202c00683e10cf9018e1b987e6803b02a40bd4009807237a461c852319b2338402485e5154a1d3c662852512b214dc2f186051a9625bc1a4852f0c4606ac5508e3b08ce002453f8a7d1df23b3c00e83730fcd00765578e9f094a062407280ab162a3ac40318aaf15421ff432880df08420072031ce2700da397c18f890a8013028443c8aa5154203d461c8cd9198a1494552874f0a46338402489590cba018c55784a51d3e3be4050837308ce00e443c8aa1134a179429b85e30c0a352c4b783490d1a38ec4b282a3105e00247588ecf0186389c0368e5f132d03d6551842f063e242a055ce9f155e2a8434680971df20dcc23388790a5e) (ReplayFast.packedGroup 6 0x3b3c40b82430b42085c12982e51a4a13940448d4b0422344415a8623015601c422e85e90c52377c5208e2f1c8e005c2978cc3154a23cc45384011baa0cdc1a98190802f23b4477801715b209f44e28719000223fa00bc8ed11de0c242f98016803323e406388ec802f09cc1be401395662d545528003003200ac4de80490d96018c00987d50d5a00ec457401380c600640158aa50ff6011c01e8a390e821684121800300921b2c4de8ab314fe2d5440b803900a20a5400b81b9030e004c007886b05121284442849111522b443308703133615ec52d822f00d901463dd8aa50ff628e43a08159102e000c02486cb11fe2acc03b805106ca15c44b682910cfa0342036c49b0ea9018e00c8535156628c404385710e4200645598087146215c4001802b137a014655287fb14721d040ac85a1102e000c02486cb11fe14d455987bb00ee0d944b685c1115204ec4ea886a80932acc55887470f76056a015c9cd003100865588a911462021c0244019956629fc5aa8aa50ff61d0440b8a390072000c4dd8879003200840ec886100c623fc35687d5123a198401d88ab077a1bb405c889f0b4a08842018a5b09cd008600188631c4e21e44dd852f1bd233645598a7f16aa3b3c55287fb0e82205c66187e9147200e45588eb300a214b43a38587189e13941f382271a22048c49a8d4b05ee049c3e880bb0e6625bc03881b1024a216c03681c10eba1f54187807d160a375474f803d1bba15fc4b8802b03360082036c879000626ec53f8b55154a1d043fd8039008e15e401e8815017223b42018a5b09cd00ae55285fd0d99006600188631c4e21e44dd852f1bd2336477c8ab314fe2d547678aa50ff61d0440b8cc30fd228e401c8e5f1546314438081230bca34943e8805103b2218447f80630eba1f9401d8b0510d6352c367826711da239461d88ab12de1ccc00c88f9112e00ac44f862300e237542d2845d1bba06bc4b886291c5e391c51e88750be2019438a83730fcd019655989f9005a1d1c548859f045223da031caa50ff61d0440b800303b223fc430887913762acc5aa8a39008e168401e88ed11ca2b0444c837f11561f9c48e886b0cfa04fc071405195662a9451c87410ff6000c558852d0e8e2a440c68587044e08a43238365096225b439084e70dc6011c121815903e200f41f5404985e20a02021c81901060a2a020c68b00a20174323402f805e006a00fcd250e9e01d4688801e8063042c34d87eb12361e32015c041156629341b280870fce0b9c4b68397037a059c33440258c8e02c200fccd905f6147469b8d39011a17b43e084b2803b2acc1bc8624802b1df4281400380062acc40383728023269c20b8410801337546f4852f1265000e559801f06e611642d580030e5a0e5c52e4003803e1e3c557801114722acc1b981830ff61d0403f84c309ce002423085690ada16ac56d80030b0a14b434d8039002a06342c2852d054602a400e8031054e08fc25e89130e6201e200ac01514ba194c4e28043110a00ac01480250a060a5c14982a5046e120406b8a7f125a107c333836d017a168c08c40438b56297432989c500520fa200acaaf031a163425e8015153900c62c283710039000e00f8ab315462a1405482a306e606342c280110ff601ec3c7807f155e130c3a08a3909ce1b8c11f8031034a163400180da80630074551401f95660dcc36c8ab300de344400887fb19b20c2c7678009013610941b985891562012455784a50e823a7c0838eb11a9638ec34185d70b0625b42b68569045208ac021809109ce0e5c66186690fd21df4285848719c200c416c83ab07ae0f6c1ea80d900ca02143e88d1912de018c03784671c76389c558804900222abc3a087fb003e026c55983730b12175c114822b072e19a43be80311bd20024083896d0dc6160c0488425090e0b641d583db0652188c22e86271a96344466c830b0d06010c66187e919c20f5c03287d112de02142b6850b01b20f542738ecf094a3a7c7588ef9075e0ed404f892d122609641278d25153608fc03680710302397c722828b071e104c3dc8157189e02b415b80fb015d018e5798a49138a01041738c4f14e624d412780631cbe033c33683b103de08fa037c0110092129c558401f9562012455784a500221d0474f80090136041c75887fb1566352c71d8aa318a20e3c02085431cbe16244e682a31d9e007c0088ab10092129a00fc373084a02dc4b68d110ca6175c2ea86d91986049c18e80b3059a01bc2b6856908c2139c09186690756027c00f87d11a32142c489811f010a25bc0a0824f056e018c09a80fb0fd902e61b6855080932acc2c4804881572a8c3808c51142605ca04dc011156202ac5578741013605dc05c82270f2e23fc22f867d059d02e60088ab10156129c2338e3b1c4e14bc05c8de91a9637545598d110c02026c43c8cd906161814219862308ba189c5578ecf13820dcc51c87410b121fec77c800901e225b438186e308c20b6442280bf1562129c1b98dd505d2105c62783ab0a860f5c6708a8f04da068454d890514d102fe72f80d512de3494575808d0e860eec29d40b981562abc558801114721d04018cab306e61624078896d0f7608a411580310e0502ae55985890091026e55985891baa2ac400880091a9638ec5518c51139a150c2f1809b15661624024409b894e))) (q (ReplayFast.packedGroup 6 0x2c3443c8501039a0724088811b085200ea009c00300262acc4dd887910c2007c367802e803f00040018013156621ec6a5874f19b2001c5868c3b0a4633844b480350d36284c06e86cb10720a5435188ff18a2021c0108eb110c6389c77c84a503560a8c3808e5f049a13e41f6801f198a05b40c7882503a2140a00fcde90a5e148c3a78cd919c225a4399862308ba0abc4b780710c523494767851d1bbe25c47178e47147a0c5443a8e9f0be2070c5068873072e375400f403b8d3a263a01ac001000e004c0018ab3010e008475888631c4e37a4297887b1a962c3461d85230e9e336467089690e66188c22e82af12de3494365887902163b3c43089bb1df212940d582a31cbe263c1b989a700620374038803b06c60a7c0ed8a870aaa23ec47980450e86008c01a8036807700040018013156621ec6a58007161a30ec291874f19b233844b482af12de218c71386cb10f2042c01880dd00e2263c4d3899b06e6021c0108eb11bd214bc399862308ba3494767886113763be425281ab054600e472f824d09f200ec030802307ee099c7178a4309ae00d44b8403b800600040d582a3049a13e443c8007131e269c4cd801315660dcc04380211d62218c43d8d4b161a1d3c66c86cb021621844dd8ef90072397c2408209005e389c6f4852f1876148c67089690e66188c22e82af12de349476784a5077a0fdc13388a1113e290c26b80090252331429280dd006a25c47178022806f25c471740318a4a284c66280258d5a05dc4eb4023862a2a7c74f402180062184365887910c626ec55981ab054600e4016818d152214b43cf88b11032082403083bd07ee099c47a8a4313f2281c1b680170d4620e447f873901c616bc3e387d30032139c2e78a5b032a2afa00bc879131e0dcc4d3804b02e212342b78281014e02944648067096d004e0008ab10a5a06ac54882a3156602c42c68646801f21e4558852d031a06ac4c78ab313ba269c2c383e7004a288c04c808f00a60eaa003cab3000233640078cc5002e001c0408d4b05961d3c627893501ba1fa4157895901ee1ccc092801315661954507858901e1004e0018013154626f469281ab1d9e29fc3a780391cbe37a4297886310f221840d88e270d9e02e442d89311a720b9c6ea8ddd12e238bc0108e470c5628f443a85f11df23a7c42885631a2221cc4a9840b0ebd001e5598007146200c2003c00300022acc0408d4b001e005c0098e5f10c60a8c0d58003137621e443086cf09f20ef447c82e511e61d0c7138cc50fd20b2c399852f1bd2188c22e88e5055e25bc69284a51d9e3be4559874f14ce0b9c2818a8b1baa00242898e9f000e00a4011837b06ca191c131402392da344468c8d2d06d237744b881971d62297c0168a050f3e060c104810512da00e453f887913760ef41b688f910c2099c4728de90d96006401187c50faa1f3c01c8a7f06da21e42528ecf1df22d5466c896d1a22174c2738d190c96190439c8c3b0512149415f80c511320194758402382d629bc3fb81950575001e7138cc50fd20b2c399852f1bd2188c22e8ef91566204c758800706e616244b880230bad00c600081ab0a6a24dc043402b934a2c2a010c5130a05005e0098cd90016003c66287e905961794302800103563b3c5598ab11d6614b458a8a7508ea21e46ea8e9f010206342c383e71a9612c417b84330092375466287e905963be45598e5f000637a429789bb10c6188c07888ed1c4e00fc32388f908ba377401489710902068471782050012133c3164013956600ba007c00115662d5400187fb00261b2c01d83e111fe003c00180130d962d5400081ab156600ec1f088ff045e1f5400b85350042074428140218a6a07ec1c0818f030e2a8c07184af052224da00bc7d500061b2c5aa8ab300760f8447f8a390e821fec53f8039137621e41de8021144a04dc44f84a3123a21ac33e801701c5003e04084c10d5a0a4401580030d962d540008ab300760f8447f87fb010213043ae886b147226ec43c8861077a1b3c47284a3112e1d040d58a670a06144c0e881d30e060f244b6802906f6003c1b2402b8a6a06ac32a850305de0c940e9800e80430db410e840314b6139a00cc9bb10f226c2009c00103562acc558852d11d211d40e8818d0b0e12043a384b1162100065598aa500261fec3a088171472000c01086cb11fe00c40098aa50ff61d0440b800300421b2c000875d10d620e44dd855680032a940008087146215c402f80130ff61d0440b800300421b2c47f866f1472090c2d081010c92013400c836505020b8c1c9802b085621ac41c89b3026500c6551842b13ba1d744ea815900d2156c2c481448057017c32481010a6a038c391818f0376085c097803705150086552800100261fec3a0881700060084551842b09ca1d743ca812e8033017c0df832b0df900065598013000621e40858b0d154a1fec3a0881714720004365867d11fe1ab4144880501c6005e001886110f226ec01e88ed11ca22644fb814f0b3d0006001887900262a943fd8741102e2ac40008ae900610006552800310f22ac4296818d0b0e12e418d801302162a8c00b81c10d5a010c000809d02f5005e5588aa30006218c04382a30e02314455287fb0e8228e44dd88790a5a0f9c17b8019031a161c25c8cc300262c3461d8cd90a4a0c4c713852f1bd2) (q (ReplayFast.packedGroup 6 0xdcc0138b09095a00bc557400f954200a40198ab306e6009c5848aa7007600544308aa90ffa089c2568aaf005600340078aa7154200a40198ab30076009c0158aa9001a005443086c5005a26ec1fb400f937e21e44dd8039003223b41b6800e805b2a9c0d583fc80572a840198ab306e6009c584803b095a2abc55381ab002a2aa405180e1160e00ac030800500e500ae5508029006600ec5598aa906e6009c4b680150ffa089c346802d003100565538aa100662acc1b98ab1004e2c2455487fd044e14b42ea845309862abc10c80150d1a00b4015403b955200cc0018aa6806f299412e4035814625b44054033804e2aac1128ab2805721e40154029956600cc01a8aa115561a340138aa70a6a283c5508aa50bfe269455487fd004a282450181e90d7a1264014402f95422a942ff8aa90ffa26940178025158500d65598027141e2a9c29a8a6680672acc112802680270d7400940179c4e005a018c00d0d9d00be51c883d09e1009e55980268053097c014402d954203fc087891e805318c40b2828c802f007400b402786e616242eb4017835238bc00b802110e9009655086450845008e3d78aa48043119c31b401d88ce18a200dc1270039005e5588eb1003500060008016803f007c1894017955608941344013802e004a00dc883094a18cc00d400195660dcc0008aaf156615bc341401f862e2c0a009c0130665006e00d8ec706660d74009401d8bc6181200dcef90a41005e77c846c80273be422b401181d60a72005c515155d001e6ea80588003000400381310021001e0058ab30002004400b800703562a8c001886100260ff4362823c802f00440008ab1080e057a009c9c707ed0046000801d156600440008aa50ff61d0440b8a3900162a8c0018a3f000e1c0c41e884511fe139c3718017110a0c9c4e381c500260ef200bc01715e21c8429a843b138e21845b588e6802f090c0ac89ae8023000400e800115662ac43cc852d154a28e43a087fb147e139c371801115620de42c386c50bad00464e5824302b207c4566801080270fac44c844c80232ac42968741147e0c6c40f85f6801f192c15d400b85d20002003c09700350006001801315462acc0038a0b000208bc0178aa30d36235a000c0030002003c2e681ab0a6a093400b84a500262a8c55980811a96001c2798a0b123a277448d8ef90d36313c66c874f1cbe2c340088c3b1d9e0954018800b000e000c0098aa3002e13cc34d8011001e14d400081ab13ba2acc016879f07d201741a783511466123428088c9038e28740c5859f05b21bec524801f0081002e7588025198a389c005854319c225a42f286051baa10cc4ac853712de1a7c22e8d2501ba03cc6ee80231c5e24bc68880ae803f022c05a40179566003c558818d0f21003e0098aa30d36001c43c81130006282c48e891b156626f40008039001e21842cd8081002e0d8c296892b11fe19f432188c30242039a00bc003000e004c55184f300021d3c66c8a0b1236247434d8b0d18762acc040800f035621e4089841113ba3be472f8017045e0254013801f002e2be400080070026003c0d580031546282c010822f1546166c43088790d3626f401c80610256099c21d80b9060621bc0148a05127a088402b402183f20814001800700262a8c27980011416246c48e869b1566020400b822f13ba06ac0078027005a166c4308879022600444de8039041200a430788ff0512190c39c88c30242296c405856f0ea1007e00f82050902018446b401f9d62389c6f4852f189e150c67089690bca2a8c34d803112b214dc00586051a9625bc1a4862308ba3b3c25280210346007a014c879154626f40e2859b10c21a6c01c843b01720c0c0c28a07101e0faa013c2a10402120403081850031005e001800700262a8c2798e271bd214bc627854300021d3c66c8ce112d21794505891b123a1a6c5868c3b1566020401889590a6e002c3028d4b12de0d24311845d001e3b3c2cd8861035621e4089841113ba3be44de80391cbe09340138003154606ac34d88790226104427989dd156626f401c802d031a01541f48033077a18bc050848d119a00a41158016804f3ac40138205090201841de82671a4a037445084d700e237546ee89711c5e391c51e862b10ea17c40e188731a22067a013ceb11c4e37a42978c4f0a86336467089690bca2a8c34d803112b214dc00586051a9625bc1a4862308ba3b3c2528021003e063c03082d080433ac47678aa30b36218425288790a5e37a40058c4f0a8633844b485e50c0a389c34d89bd0072352c01889590a6e25bc1a4862308ba007c30788ff0cfa190c3c98a6b1185007e62785430bca256429b896f15461a6c00888791c4e26f41de80dd114201c46ea80231bba00da007c1ab00062c3461d8aa309e61a6c2978de9189e150c3a78cd919c225a42f28e271416247448d8ef9156626f472f8ab1031a14b42c3883f09722ba468882f71a9600c43e88d190e8a024c4b7862300e21174007822f012a1ab47678cc5003e21e4150877511da06141dd401f82aa28546ef89711c5e391c51e862b156e1d7c4f9830e801f2a8c5598ab10b0e14b40c681ab09e61a6c0088b0d07d2288c047804f001e009c08b4013800206ac151800700062acc04380130b9a184429a805b14620e042b8850906ca0b8c1458393011e) (ReplayFast.packedGroup 4 0x1552000455080030d1a0044555400380222aac55380090356001c00189bb0016218400282e710f21b3a004c01100110016550800d000a089c3a3400995662a9c55580031376002443c800e80132abc0048aaa800b001c550800500d60032007c00714960c7419086470006002c4308aa111ee1d1c0188a4c80132a9455080230eba2a94001800b0012003a000c001154d003e0078a8880030004559401195660894538400395662a9c554800315560dcc403400f81de0042005cab100162a9c558852d000e0b9c0d58aa9154216f4011400b8f1e2aba004caa1101217fc4d28024800f053c76780290a5e37a40138ab3044a352c6ea8c390a46344400d84330c46003c5538cd9003e0684482885b15422aa4019803b00261ff41138aaf0e7e286c01b821906e6389c01a8009001a2abc39f8a1b06e600d411380371d3e2184046896d001603e44058a9b0cfa001c14780170c8e397c19783fd1559004e014852f1bd2009c55982251a96375461c85231a22006c2198623001e00cc5548aa1154e336400f81a1120a216c0a78ab11d6608a4115808d0ffa089c5578e9f0ea600dc10c8e270012007454d80071c5e008419d86331d9e0f7c0098e5f10a9003e00780331566))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a00000404000000000000400080400a000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a00000404000000000000400080400a000000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a00000404000000000000400080400a000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 85, 87, 98, 107, 122, 174, 182, 205, 207, 219, 234, 242] 0x404000800a00000404000000000000400080400a000000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
